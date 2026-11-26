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
Require Import p126_is_sorted.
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

(*----- Function p126_is_sorted -----*)

Definition p126_is_sorted_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p126_is_sorted_safety_wit_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p126_is_sorted_safety_wit_3 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p126_is_sorted_safety_wit_4 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p126_is_sorted_safety_wit_5 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p126_is_sorted_safety_wit_6 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p126_is_sorted_safety_wit_7 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p126_is_sorted_safety_wit_8 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((i - 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 2 )) ”
.

Definition p126_is_sorted_safety_wit_9 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p126_is_sorted_safety_wit_10 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) = (Znth (i - 2 ) input_l 0)) ” 
  &&  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p126_is_sorted_safety_wit_11 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) <> (Znth (i - 2 ) input_l 0)) ” 
  &&  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p126_is_sorted_safety_wit_12 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i < 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p126_is_sorted_safety_wit_13 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) <> (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p126_is_sorted_safety_wit_14 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i >= lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p126_is_sorted_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= 1) ” 
  &&  “ (1 <= (lst_size_pre + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (1) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p126_is_sorted_entail_wit_2_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) <> (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) ((i + 1 )) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
.

Definition p126_is_sorted_entail_wit_2_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i < 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) ((i + 1 )) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
.

Definition p126_is_sorted_entail_wit_2_3 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) <> (Znth (i - 2 ) input_l 0)) ” 
  &&  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) ((i + 1 )) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
.

Definition p126_is_sorted_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i >= lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  (“ (1 = 0) ” 
  &&  “ (problem_126_spec input_l false ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l ))
  ||
  (“ (1 = 1) ” 
  &&  “ (problem_126_spec input_l true ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l ))
.

Definition p126_is_sorted_return_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) = (Znth (i - 2 ) input_l 0)) ” 
  &&  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  (“ (0 = 0) ” 
  &&  “ (problem_126_spec input_l false ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l ))
  ||
  (“ (0 = 1) ” 
  &&  “ (problem_126_spec input_l true ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l ))
.

Definition p126_is_sorted_return_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) < (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  (“ (0 = 0) ” 
  &&  “ (problem_126_spec input_l false ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l ))
  ||
  (“ (0 = 1) ” 
  &&  “ (problem_126_spec input_l true ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l ))
.

Definition p126_is_sorted_partial_solve_wit_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (((lst + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i lst i 0 lst_size input_l )
.

Definition p126_is_sorted_partial_solve_wit_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (((lst + ((i - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (i - 1 ) input_l 0))
  **  (IntArray.missing_i lst (i - 1 ) 0 lst_size input_l )
.

Definition p126_is_sorted_partial_solve_wit_3 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (((lst + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i lst i 0 lst_size input_l )
.

Definition p126_is_sorted_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (((lst + ((i - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (i - 1 ) input_l 0))
  **  (IntArray.missing_i lst (i - 1 ) 0 lst_size input_l )
.

Definition p126_is_sorted_partial_solve_wit_5 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (((lst + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i lst i 0 lst_size input_l )
.

Definition p126_is_sorted_partial_solve_wit_6 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (lst: Z) (lst_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  “ ((Znth i input_l 0) = (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i input_l 0) >= (Znth (i - 1 ) input_l 0)) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= (lst_size + 1 )) ” 
  &&  “ (problem_126_pre input_l ) ” 
  &&  “ (problem_126_ok (sublist (0) (i) (input_l)) ) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_126_pre input_l ) ”
  &&  (((lst + ((i - 2 ) * sizeof(INT) ) )) # Int  |-> (Znth (i - 2 ) input_l 0))
  **  (IntArray.missing_i lst (i - 2 ) 0 lst_size input_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p126_is_sorted_safety_wit_1 : p126_is_sorted_safety_wit_1.
Axiom proof_of_p126_is_sorted_safety_wit_2 : p126_is_sorted_safety_wit_2.
Axiom proof_of_p126_is_sorted_safety_wit_3 : p126_is_sorted_safety_wit_3.
Axiom proof_of_p126_is_sorted_safety_wit_4 : p126_is_sorted_safety_wit_4.
Axiom proof_of_p126_is_sorted_safety_wit_5 : p126_is_sorted_safety_wit_5.
Axiom proof_of_p126_is_sorted_safety_wit_6 : p126_is_sorted_safety_wit_6.
Axiom proof_of_p126_is_sorted_safety_wit_7 : p126_is_sorted_safety_wit_7.
Axiom proof_of_p126_is_sorted_safety_wit_8 : p126_is_sorted_safety_wit_8.
Axiom proof_of_p126_is_sorted_safety_wit_9 : p126_is_sorted_safety_wit_9.
Axiom proof_of_p126_is_sorted_safety_wit_10 : p126_is_sorted_safety_wit_10.
Axiom proof_of_p126_is_sorted_safety_wit_11 : p126_is_sorted_safety_wit_11.
Axiom proof_of_p126_is_sorted_safety_wit_12 : p126_is_sorted_safety_wit_12.
Axiom proof_of_p126_is_sorted_safety_wit_13 : p126_is_sorted_safety_wit_13.
Axiom proof_of_p126_is_sorted_safety_wit_14 : p126_is_sorted_safety_wit_14.
Axiom proof_of_p126_is_sorted_entail_wit_1 : p126_is_sorted_entail_wit_1.
Axiom proof_of_p126_is_sorted_entail_wit_2_1 : p126_is_sorted_entail_wit_2_1.
Axiom proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Axiom proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Axiom proof_of_p126_is_sorted_return_wit_1 : p126_is_sorted_return_wit_1.
Axiom proof_of_p126_is_sorted_return_wit_2 : p126_is_sorted_return_wit_2.
Axiom proof_of_p126_is_sorted_return_wit_3 : p126_is_sorted_return_wit_3.
Axiom proof_of_p126_is_sorted_partial_solve_wit_1 : p126_is_sorted_partial_solve_wit_1.
Axiom proof_of_p126_is_sorted_partial_solve_wit_2 : p126_is_sorted_partial_solve_wit_2.
Axiom proof_of_p126_is_sorted_partial_solve_wit_3 : p126_is_sorted_partial_solve_wit_3.
Axiom proof_of_p126_is_sorted_partial_solve_wit_4 : p126_is_sorted_partial_solve_wit_4.
Axiom proof_of_p126_is_sorted_partial_solve_wit_5 : p126_is_sorted_partial_solve_wit_5.
Axiom proof_of_p126_is_sorted_partial_solve_wit_6 : p126_is_sorted_partial_solve_wit_6.

End VC_Correct.
