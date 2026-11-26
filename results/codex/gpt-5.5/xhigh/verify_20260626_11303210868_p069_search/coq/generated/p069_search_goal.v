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
Require Import p069_search.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p069_search -----*)

Definition p069_search_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  ((( &( "freq_size" ) )) # Int  |->_)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p069_search_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (vals = 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (vals <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (cnts = 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (cnts <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (cnts <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  ((( &( "has" ) )) # Int  |->_)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (cnts <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (cnts <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (freq_size: Z) (j: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) (vals_l: (@list Z)) (cnts_l: (@list Z)) ,
  “ (i < lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i 0 vals_l cnts_l has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (((Znth (j - 0 ) cnts_inner 0) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (j - 0 ) cnts_inner 0) + 1 )) ”
.

Definition p069_search_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (j: Z) (freq_size: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) ,
  “ (current <> (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_inner )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p069_search_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_19 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (has <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_23 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (has <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_24 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (has = 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_25 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (has = 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_26 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (has = 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_27 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_base: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (current: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ ((Zlength (cnts_base)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_base )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_28 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_base: (@list Z)) (cnts_after: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after))) ” 
  &&  “ (cnts_after = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  “ ((freq_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (freq_size + 1 )) ”
.

Definition p069_search_safety_wit_29 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_base: (@list Z)) (cnts_after: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after))) ” 
  &&  “ (cnts_after = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_30 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_base: (@list Z)) (cnts_after: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after))) ” 
  &&  “ (cnts_after = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p069_search_safety_wit_31 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_base: (@list Z)) (cnts_after: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after))) ” 
  &&  “ (cnts_after = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_32 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_base: (@list Z)) (cnts_after: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (max = (-1)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after))) ” 
  &&  “ (cnts_after = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_33 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_base: (@list Z)) (cnts_after: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (current = 1) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after))) ” 
  &&  “ (cnts_after = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_34 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_next: (@list Z)) (cnts_next: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_next))) ” 
  &&  “ ((Zlength (cnts_next)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_next cnts_next max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_next )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_next )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p069_search_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full retval lst_size_pre )
  **  (IntArray.undef_full retval_2 lst_size_pre )
.

Definition p069_search_entail_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (freq_size: Z) ,
  “ (cnts <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (freq_size = 0) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_full vals lst_size_pre )
  **  (IntArray.undef_full cnts lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (INT_MIN <= 0) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= 0) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l 0 vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (freq_size: Z) (j: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) (vals_l: (@list Z)) (cnts_l: (@list Z)) ,
  “ (i < lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < (Znth i input_l 0)) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ ((Znth i input_l 0) = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i 0 vals_l cnts_l 0 max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i 0 vals_l cnts_l has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_inner: (@list Z))  (vals_inner: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i 0 vals_inner cnts_inner has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (j: Z) (freq_size: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) ,
  “ (current = (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_6_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ ((Znth (j - 0 ) vals_inner 0) > max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) 0) >= (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_hit: (@list Z))  (vals_hit: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_hit))) ” 
  &&  “ ((Zlength (cnts_hit)) = freq_size) ” 
  &&  “ (1 = 1) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_hit cnts_hit (Znth (j - 0 ) vals_inner 0) ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_hit )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_hit )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_6_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) 0) < (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_hit: (@list Z))  (vals_hit: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_hit))) ” 
  &&  “ ((Zlength (cnts_hit)) = freq_size) ” 
  &&  “ (1 = 1) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_hit cnts_hit max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_hit )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_hit )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_6_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ ((Znth (j - 0 ) vals_inner 0) <= max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) 0) >= (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_hit: (@list Z))  (vals_hit: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_hit))) ” 
  &&  “ ((Zlength (cnts_hit)) = freq_size) ” 
  &&  “ (1 = 1) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_hit cnts_hit max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_hit )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_hit )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (j: Z) (freq_size: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) (vals_inner_2: (@list Z)) (cnts_inner_2: (@list Z)) ,
  “ (current <> (Znth (j - 0 ) vals_inner_2 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_inner_2))) ” 
  &&  “ ((Zlength (cnts_inner_2)) = freq_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner_2 cnts_inner_2 has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_inner_2 )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_inner: (@list Z))  (vals_inner: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i (j + 1 ) vals_inner cnts_inner has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_8_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (j: Z) (cnts_inner: (@list Z)) (vals_inner: (@list Z)) (freq_size: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) ,
  “ (j >= freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  (EX (cnts_scan: (@list Z))  (vals_scan: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre ))
  ||
  (EX (cnts_scan: (@list Z))  (vals_scan: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre ))
  ||
  (EX (cnts_scan: (@list Z))  (vals_scan: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre ))
  ||
  (EX (cnts_scan: (@list Z))  (vals_scan: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre ))
.

Definition p069_search_entail_wit_8_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_hit: (@list Z)) (cnts_hit: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_hit))) ” 
  &&  “ ((Zlength (cnts_hit)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_hit cnts_hit max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_hit )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_hit )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  (EX (cnts_scan: (@list Z))  (vals_scan: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre ))
  ||
  (EX (cnts_scan: (@list Z))  (vals_scan: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre ))
  ||
  (EX (cnts_scan: (@list Z))  (vals_scan: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre ))
  ||
  (EX (cnts_scan: (@list Z))  (vals_scan: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre ))
.

Definition p069_search_entail_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) ,
  “ (has = 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.seg vals 0 (freq_size + 1 ) (app (vals_scan) ((cons (current) (nil)))) )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_base: (@list Z))  (vals_after: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ ((Zlength (cnts_base)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_base )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after_2: (@list Z)) (cnts_base_2: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (current: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after_2))) ” 
  &&  “ ((Zlength (cnts_base_2)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after_2 cnts_base_2 max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_base_2) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  EX (cnts_after: (@list Z))  (cnts_base: (@list Z))  (vals_after: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after))) ” 
  &&  “ (cnts_after = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
.

Definition p069_search_entail_wit_12_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after_2: (@list Z)) (cnts_base: (@list Z)) (cnts_after_2: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (current = 1) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after_2))) ” 
  &&  “ (cnts_after_2 = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after_2 cnts_base max current freq_size ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after_2 )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  EX (cnts_after: (@list Z))  (vals_after: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (freq_size + 1 )) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= lst_size_pre) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ ((Zlength (cnts_after)) = (freq_size + 1 )) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_after cnts_after 1 current (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
.

Definition p069_search_entail_wit_12_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after_2: (@list Z)) (cnts_base: (@list Z)) (cnts_after_2: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (max <> (-1)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after_2))) ” 
  &&  “ (cnts_after_2 = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after_2 cnts_base max current freq_size ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after_2 )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  EX (cnts_after: (@list Z))  (vals_after: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (freq_size + 1 )) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= lst_size_pre) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ ((Zlength (cnts_after)) = (freq_size + 1 )) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_after cnts_after max current (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
.

Definition p069_search_entail_wit_12_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after_2: (@list Z)) (cnts_base: (@list Z)) (cnts_after_2: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (current: Z) ,
  “ (current <> 1) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_base))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_after_2))) ” 
  &&  “ (cnts_after_2 = (app (cnts_base) ((cons (1) (nil))))) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after_2 cnts_base max current freq_size ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after_2 )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  EX (cnts_after: (@list Z))  (vals_after: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (freq_size + 1 )) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= lst_size_pre) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ ((Zlength (cnts_after)) = (freq_size + 1 )) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_after cnts_after max current (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_after )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
.

Definition p069_search_entail_wit_13_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_after: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (current: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_after))) ” 
  &&  “ ((Zlength (cnts_after)) = freq_size) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_after cnts_after max current freq_size 1 ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_after )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_after )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_next: (@list Z))  (vals_next: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_next))) ” 
  &&  “ ((Zlength (cnts_next)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_next cnts_next max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_next )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_next )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_13_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (has <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_next: (@list Z))  (vals_next: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_next))) ” 
  &&  “ ((Zlength (cnts_next)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_next cnts_next max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_next )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_next )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_13_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (has <> 0) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (has = 1) ” 
  &&  “ (has <> 0) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_next: (@list Z))  (vals_next: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_next))) ” 
  &&  “ ((Zlength (cnts_next)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_next cnts_next max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_next )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_next )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_next: (@list Z)) (cnts_next: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_next))) ” 
  &&  “ ((Zlength (cnts_next)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_next cnts_next max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_next )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_next )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_final: (@list Z))  (vals_final: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_final))) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (search_outer_state_69 input_l lst_size_pre vals_final cnts_final max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_final )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (vals_final: (@list Z)) (cnts_final: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_final))) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (search_outer_state_69 input_l lst_size_pre vals_final cnts_final max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (cnts_final: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p069_search_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p069_search_partial_solve_wit_1_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |->_)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p069_search_partial_solve_wit_1_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) ,
  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p069_search_partial_solve_wit_1 := p069_search_partial_solve_wit_1_pure -> p069_search_partial_solve_wit_1_aux.

Definition p069_search_partial_solve_wit_2_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p069_search_partial_solve_wit_2_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.undef_full retval lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.undef_full retval lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p069_search_partial_solve_wit_2 := p069_search_partial_solve_wit_2_pure -> p069_search_partial_solve_wit_2_aux.

Definition p069_search_partial_solve_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (freq_size: Z) (j: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) (vals_l: (@list Z)) (cnts_l: (@list Z)) ,
  “ (i < lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (j: Z) (freq_size: Z) (has: Z) (current: Z) (i: Z) (cnts: Z) (vals: Z) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) ,
  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (((vals + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) vals_inner 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_inner )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (((cnts + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) cnts_inner 0))
  **  (IntArray.missing_i cnts j 0 freq_size cnts_inner )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_inner )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (((cnts + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i cnts j 0 freq_size cnts_inner )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (((cnts + (j * sizeof(INT) ) )) # Int  |-> (Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) 0))
  **  (IntArray.missing_i cnts j 0 freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (((vals + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) vals_inner 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_inner )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) 0) >= (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) 0) >= (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (((vals + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) vals_inner 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_inner )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_inner: (@list Z)) (cnts_inner: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (j: Z) (freq_size: Z) (current: Z) (has: Z) (max: Z) ,
  “ ((Znth (j - 0 ) vals_inner 0) > max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) 0) >= (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_inner )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((Znth (j - 0 ) vals_inner 0) > max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) 0) >= (Znth (j - 0 ) vals_inner 0)) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (freq_size = (Zlength (vals_inner))) ” 
  &&  “ ((Zlength (cnts_inner)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (current = (Znth j vals_inner 0)) ” 
  &&  “ (search_inner_state_69 input_l i j vals_inner cnts_inner has max ) ”
  &&  (((vals + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) vals_inner 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_inner )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_inner 0) + 1 )) (cnts_inner)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_scan: (@list Z)) (cnts_scan: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_scan))) ” 
  &&  “ ((Zlength (cnts_scan)) = freq_size) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_scan cnts_scan has max ) ”
  &&  (((vals + (freq_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_scan )
  **  (IntArray.seg cnts 0 freq_size cnts_scan )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_after: (@list Z)) (cnts_base: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (has: Z) (j: Z) (freq_size: Z) (current: Z) (max: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ ((Zlength (cnts_base)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_base )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (has = 0) ” 
  &&  “ (j = freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_after))) ” 
  &&  “ ((Zlength (cnts_base)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_after cnts_base max current freq_size ) ”
  &&  (((cnts + (freq_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_after )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_base )
.

Definition p069_search_partial_solve_wit_13_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (vals_final: (@list Z)) (cnts_final: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_final))) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (search_outer_state_69 input_l lst_size_pre vals_final cnts_final max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_final )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (vals_final))) ”
.

Definition p069_search_partial_solve_wit_13_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals: Z) (cnts: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) (max: Z) (vals_final: (@list Z)) (cnts_final: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_final))) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (search_outer_state_69 input_l lst_size_pre vals_final cnts_final max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_final )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (vals_final))) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_final))) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (search_outer_state_69 input_l lst_size_pre vals_final cnts_final max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_final )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_13 := p069_search_partial_solve_wit_13_pure -> p069_search_partial_solve_wit_13_aux.

Definition p069_search_partial_solve_wit_14_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (cnts_final: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (cnts <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_final))) ”
.

Definition p069_search_partial_solve_wit_14_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (cnts_final: (@list Z)) (vals: Z) (cnts: Z) (max: Z) (i: Z) (current: Z) (has: Z) (j: Z) (freq_size: Z) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (cnts <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_final))) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_spec input_l max ) ” 
  &&  “ (i = lst_size_pre) ” 
  &&  “ (INT_MIN <= current) ” 
  &&  “ (current <= INT_MAX) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ ((Zlength (cnts_final)) = freq_size) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_final )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
.

Definition p069_search_partial_solve_wit_14 := p069_search_partial_solve_wit_14_pure -> p069_search_partial_solve_wit_14_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p069_search_safety_wit_1 : p069_search_safety_wit_1.
Axiom proof_of_p069_search_safety_wit_2 : p069_search_safety_wit_2.
Axiom proof_of_p069_search_safety_wit_3 : p069_search_safety_wit_3.
Axiom proof_of_p069_search_safety_wit_4 : p069_search_safety_wit_4.
Axiom proof_of_p069_search_safety_wit_5 : p069_search_safety_wit_5.
Axiom proof_of_p069_search_safety_wit_6 : p069_search_safety_wit_6.
Axiom proof_of_p069_search_safety_wit_7 : p069_search_safety_wit_7.
Axiom proof_of_p069_search_safety_wit_8 : p069_search_safety_wit_8.
Axiom proof_of_p069_search_safety_wit_9 : p069_search_safety_wit_9.
Axiom proof_of_p069_search_safety_wit_10 : p069_search_safety_wit_10.
Axiom proof_of_p069_search_safety_wit_11 : p069_search_safety_wit_11.
Axiom proof_of_p069_search_safety_wit_12 : p069_search_safety_wit_12.
Axiom proof_of_p069_search_safety_wit_13 : p069_search_safety_wit_13.
Axiom proof_of_p069_search_safety_wit_14 : p069_search_safety_wit_14.
Axiom proof_of_p069_search_safety_wit_15 : p069_search_safety_wit_15.
Axiom proof_of_p069_search_safety_wit_16 : p069_search_safety_wit_16.
Axiom proof_of_p069_search_safety_wit_17 : p069_search_safety_wit_17.
Axiom proof_of_p069_search_safety_wit_18 : p069_search_safety_wit_18.
Axiom proof_of_p069_search_safety_wit_19 : p069_search_safety_wit_19.
Axiom proof_of_p069_search_safety_wit_20 : p069_search_safety_wit_20.
Axiom proof_of_p069_search_safety_wit_21 : p069_search_safety_wit_21.
Axiom proof_of_p069_search_safety_wit_22 : p069_search_safety_wit_22.
Axiom proof_of_p069_search_safety_wit_23 : p069_search_safety_wit_23.
Axiom proof_of_p069_search_safety_wit_24 : p069_search_safety_wit_24.
Axiom proof_of_p069_search_safety_wit_25 : p069_search_safety_wit_25.
Axiom proof_of_p069_search_safety_wit_26 : p069_search_safety_wit_26.
Axiom proof_of_p069_search_safety_wit_27 : p069_search_safety_wit_27.
Axiom proof_of_p069_search_safety_wit_28 : p069_search_safety_wit_28.
Axiom proof_of_p069_search_safety_wit_29 : p069_search_safety_wit_29.
Axiom proof_of_p069_search_safety_wit_30 : p069_search_safety_wit_30.
Axiom proof_of_p069_search_safety_wit_31 : p069_search_safety_wit_31.
Axiom proof_of_p069_search_safety_wit_32 : p069_search_safety_wit_32.
Axiom proof_of_p069_search_safety_wit_33 : p069_search_safety_wit_33.
Axiom proof_of_p069_search_safety_wit_34 : p069_search_safety_wit_34.
Axiom proof_of_p069_search_entail_wit_1 : p069_search_entail_wit_1.
Axiom proof_of_p069_search_entail_wit_2 : p069_search_entail_wit_2.
Axiom proof_of_p069_search_entail_wit_3 : p069_search_entail_wit_3.
Axiom proof_of_p069_search_entail_wit_4 : p069_search_entail_wit_4.
Axiom proof_of_p069_search_entail_wit_5 : p069_search_entail_wit_5.
Axiom proof_of_p069_search_entail_wit_6_1 : p069_search_entail_wit_6_1.
Axiom proof_of_p069_search_entail_wit_6_2 : p069_search_entail_wit_6_2.
Axiom proof_of_p069_search_entail_wit_6_3 : p069_search_entail_wit_6_3.
Axiom proof_of_p069_search_entail_wit_7 : p069_search_entail_wit_7.
Axiom proof_of_p069_search_entail_wit_8_1 : p069_search_entail_wit_8_1.
Axiom proof_of_p069_search_entail_wit_8_2 : p069_search_entail_wit_8_2.
Axiom proof_of_p069_search_entail_wit_9 : p069_search_entail_wit_9.
Axiom proof_of_p069_search_entail_wit_10 : p069_search_entail_wit_10.
Axiom proof_of_p069_search_entail_wit_11 : p069_search_entail_wit_11.
Axiom proof_of_p069_search_entail_wit_12_1 : p069_search_entail_wit_12_1.
Axiom proof_of_p069_search_entail_wit_12_2 : p069_search_entail_wit_12_2.
Axiom proof_of_p069_search_entail_wit_12_3 : p069_search_entail_wit_12_3.
Axiom proof_of_p069_search_entail_wit_13_1 : p069_search_entail_wit_13_1.
Axiom proof_of_p069_search_entail_wit_13_2 : p069_search_entail_wit_13_2.
Axiom proof_of_p069_search_entail_wit_13_3 : p069_search_entail_wit_13_3.
Axiom proof_of_p069_search_entail_wit_14 : p069_search_entail_wit_14.
Axiom proof_of_p069_search_entail_wit_15 : p069_search_entail_wit_15.
Axiom proof_of_p069_search_entail_wit_16 : p069_search_entail_wit_16.
Axiom proof_of_p069_search_entail_wit_17 : p069_search_entail_wit_17.
Axiom proof_of_p069_search_return_wit_1 : p069_search_return_wit_1.
Axiom proof_of_p069_search_partial_solve_wit_1_pure : p069_search_partial_solve_wit_1_pure.
Axiom proof_of_p069_search_partial_solve_wit_1 : p069_search_partial_solve_wit_1.
Axiom proof_of_p069_search_partial_solve_wit_2_pure : p069_search_partial_solve_wit_2_pure.
Axiom proof_of_p069_search_partial_solve_wit_2 : p069_search_partial_solve_wit_2.
Axiom proof_of_p069_search_partial_solve_wit_3 : p069_search_partial_solve_wit_3.
Axiom proof_of_p069_search_partial_solve_wit_4 : p069_search_partial_solve_wit_4.
Axiom proof_of_p069_search_partial_solve_wit_5 : p069_search_partial_solve_wit_5.
Axiom proof_of_p069_search_partial_solve_wit_6 : p069_search_partial_solve_wit_6.
Axiom proof_of_p069_search_partial_solve_wit_7 : p069_search_partial_solve_wit_7.
Axiom proof_of_p069_search_partial_solve_wit_8 : p069_search_partial_solve_wit_8.
Axiom proof_of_p069_search_partial_solve_wit_9 : p069_search_partial_solve_wit_9.
Axiom proof_of_p069_search_partial_solve_wit_10 : p069_search_partial_solve_wit_10.
Axiom proof_of_p069_search_partial_solve_wit_11 : p069_search_partial_solve_wit_11.
Axiom proof_of_p069_search_partial_solve_wit_12 : p069_search_partial_solve_wit_12.
Axiom proof_of_p069_search_partial_solve_wit_13_pure : p069_search_partial_solve_wit_13_pure.
Axiom proof_of_p069_search_partial_solve_wit_13 : p069_search_partial_solve_wit_13.
Axiom proof_of_p069_search_partial_solve_wit_14_pure : p069_search_partial_solve_wit_14_pure.
Axiom proof_of_p069_search_partial_solve_wit_14 : p069_search_partial_solve_wit_14.

End VC_Correct.
