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
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ False ”
.

Definition p069_search_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ False ”
.

Definition p069_search_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  ((( &( "has" ) )) # Int  |->_)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ”
  &&  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (has_v: Z) (j_v: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  ((( &( "has" ) )) # Int  |-> has_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_14 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_l )
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (((Znth (j - 0 ) cnts_l 0) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (j - 0 ) cnts_l 0) + 1 )) ”
.

Definition p069_search_safety_wit_15 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_l )
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_16 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_17 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (has: Z) (lst_size: Z) (j: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_state_69 input_l i (j + 1 ) vals_l cnts_l has max ) ”
  &&  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p069_search_safety_wit_18 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (has: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l has max ) ”
  &&  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_19 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_20 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
|--
  “ ((freq_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (freq_size + 1 )) ”
.

Definition p069_search_safety_wit_21 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_22 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p069_search_safety_wit_23 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_24 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (max = (-1)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_25 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = 1) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_26 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current_v: Z) (has_v: Z) (j_v: Z) (lst_size: Z) (i: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max ) ”
  &&  ((( &( "current" ) )) # Int  |-> current_v)
  **  ((( &( "has" ) )) # Int  |-> has_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p069_search_entail_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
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
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (vals_l))) ” 
  &&  “ (0 = (Zlength (cnts_l))) ” 
  &&  “ ((-1) >= (-1)) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (search_outer_state_69 input_l 0 vals_l cnts_l (-1) ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg retval 0 0 vals_l )
  **  (IntArray.undef_seg retval 0 lst_size_pre )
  **  (IntArray.seg retval_2 0 0 cnts_l )
  **  (IntArray.undef_seg retval_2 0 lst_size_pre )
.

Definition p069_search_entail_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (max >= (-1)) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (search_outer_state_69 input_l i vals_l_2 cnts_l_2 max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ ((Znth i input_l 0) = (Znth i input_l 0)) ” 
  &&  “ (0 < (Znth i input_l 0)) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (freq_size: Z) (max: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_outer_state_69 input_l i vals_l_2 cnts_l_2 max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_state_69 input_l i 0 vals_l cnts_l 0 max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (cnts: Z) (vals: Z) (has: Z) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (current: Z) (j_v: Z) ,
  “ (current = (Znth (j_v - 0 ) vals_l_2 0)) ” 
  &&  “ (j_v < freq_size) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_inner_state_69 input_l i j_v vals_l_2 cnts_l_2 has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j_v vals_l 0)) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j_v cnts_l 0)) ” 
  &&  “ ((Znth j_v cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j_v vals_l cnts_l has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_5_1 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ ((Znth (j - 0 ) vals_l 0) > max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) >= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (0 <= (Znth j cnts_l_2 0)) ” 
  &&  “ ((Znth j cnts_l_2 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l_2 has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l_2: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l_2 cnts_l 1 (Znth (j - 0 ) vals_l 0) ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_entail_wit_5_2 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) < (Znth (j - 0 ) vals_l_2 0)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l_2 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (0 <= (Znth j cnts_l_2 0)) ” 
  &&  “ ((Znth j cnts_l_2 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l 1 max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_entail_wit_5_3 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ ((Znth (j - 0 ) vals_l_2 0) <= max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) >= (Znth (j - 0 ) vals_l_2 0)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l_2 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (0 <= (Znth j cnts_l_2 0)) ” 
  &&  “ ((Znth j cnts_l_2 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l 1 max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_entail_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (cnts: Z) (vals: Z) (has: Z) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (current: Z) (j_v: Z) ,
  “ (current <> (Znth (j_v - 0 ) vals_l_2 0)) ” 
  &&  “ (j_v < freq_size) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_inner_state_69 input_l i j_v vals_l_2 cnts_l_2 has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_state_69 input_l i (j_v + 1 ) vals_l cnts_l has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (has: Z) (lst_size: Z) (j: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (has = 0) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_inner_state_69 input_l i (j + 1 ) vals_l_2 cnts_l_2 has max ) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_state_69 input_l i (j + 1 ) vals_l cnts_l has max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_8_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (cnts: Z) (vals: Z) (has: Z) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (current: Z) (j_v: Z) ,
  “ (j_v >= freq_size) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_inner_state_69 input_l i j_v vals_l_2 cnts_l_2 has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_8_2 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (has: Z) (lst_size: Z) (j: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (has = 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l has max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_entail_wit_9 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (has: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (has = 0) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max ) ”
  &&  (IntArray.seg vals 0 (freq_size + 1 ) (app (vals_l_2) ((cons (current) (nil)))) )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  ((( &( "has" ) )) # Int  |-> has)
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_entail_wit_10_1 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = 1) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l_2)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l_2)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l_2) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_l))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_l cnts_l 1 current (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_l )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
.

Definition p069_search_entail_wit_10_2 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (max <> (-1)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l_2)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l_2)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l_2) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_l))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_l cnts_l max current (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_l )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
.

Definition p069_search_entail_wit_10_3 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (j_v: Z) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current <> 1) ” 
  &&  “ (max = (-1)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l_2)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l_2)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size ) ”
  &&  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l_2) ((cons (1) (nil)))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_l))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_l cnts_l max current (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_l )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
.

Definition p069_search_entail_wit_11_1 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_l_2 cnts_l_2 max current freq_size 1 ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z))  (j_v: Z)  (has_v: Z) ,
  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max ) ”
  &&  ((( &( "has" ) )) # Int  |-> has_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_entail_wit_11_2 := 
forall (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (current: Z) (i: Z) (has: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (has <> 0) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_entail_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (lst_size: Z) (i: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l_2 cnts_l_2 max ) ”
  &&  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (max >= (-1)) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max ) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (j_v: Z) (has_v: Z) (current_v: Z) ,
  “ (i >= lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (max >= (-1)) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (search_outer_state_69 input_l i vals_l_2 cnts_l_2 max ) ”
  &&  ((( &( "current" ) )) # Int  |-> current_v)
  **  ((( &( "has" ) )) # Int  |-> has_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (i = lst_size_pre) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l lst_size_pre vals_l cnts_l max ) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_entail_wit_14 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l_2: (@list Z)) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (i = lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l_2))) ” 
  &&  “ (search_outer_state_69 input_l lst_size vals_l cnts_l_2 max ) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  EX (cnts_l: (@list Z)) ,
  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_entail_wit_15 := 
forall (input_l: (@list Z)) (cnts_l: (@list Z)) (freq_size: Z) (lst_size: Z) (max: Z) (lst: Z) ,
  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.full lst lst_size input_l )
|--
  EX (j_v: Z)  (has_v: Z)  (current_v: Z)  (i_v: Z)  (vals_v: Z) ,
  “ (problem_69_spec input_l max ) ”
  &&  ((( &( "vals" ) )) # Ptr  |-> vals_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  ((( &( "current" ) )) # Int  |-> current_v)
  **  ((( &( "has" ) )) # Int  |-> has_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  (IntArray.full lst lst_size input_l )
.

Definition p069_search_return_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (lst_size: Z) (lst: Z) ,
  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.full lst lst_size input_l )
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
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) ,
  “ (i < lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (max >= (-1)) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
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
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (max >= (-1)) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (((lst_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (cnts: Z) (vals: Z) (has: Z) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (current: Z) (j_v: Z) ,
  “ (j_v < freq_size) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_state_69 input_l i j_v vals_l cnts_l has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (j_v < freq_size) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_state_69 input_l i j_v vals_l cnts_l has max ) ”
  &&  (((vals + (j_v * sizeof(INT) ) )) # Int  |-> (Znth (j_v - 0 ) vals_l 0))
  **  (IntArray.missing_i vals j_v 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_5 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((cnts + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) cnts_l 0))
  **  (IntArray.missing_i cnts j 0 freq_size cnts_l )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_partial_solve_wit_6 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((cnts + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i cnts j 0 freq_size cnts_l )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_partial_solve_wit_7 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((cnts + (j * sizeof(INT) ) )) # Int  |-> (Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0))
  **  (IntArray.missing_i cnts j 0 freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_partial_solve_wit_8 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((vals + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) vals_l 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_partial_solve_wit_9 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0) >= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0) >= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((vals + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) vals_l 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_partial_solve_wit_10 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (j: Z) (lst_size: Z) (freq_size: Z) (max: Z) (has: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ ((Znth (j - 0 ) vals_l 0) > max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0) >= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ ((Znth (j - 0 ) vals_l 0) > max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0) >= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (current = (Znth j vals_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 <= (Znth j cnts_l 0)) ” 
  &&  “ ((Znth j cnts_l 0) < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((vals + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) vals_l 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_partial_solve_wit_11 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (has: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (has = 0) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l has max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (has = 0) ” 
  &&  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 <= has) ” 
  &&  “ (has <= 1) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l has max ) ”
  &&  (((vals + (freq_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_partial_solve_wit_12 := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (current: Z) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (current = (Znth i input_l 0)) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size) ” 
  &&  “ ((Zlength (vals_l)) = (freq_size + 1 )) ” 
  &&  “ ((Zlength (cnts_l)) = freq_size) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (((cnts + (freq_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
.

Definition p069_search_partial_solve_wit_13_pure := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (i = lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l lst_size vals_l cnts_l max ) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (vals <> 0) ”
.

Definition p069_search_partial_solve_wit_13_aux := 
forall (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (i: Z) (lst_size: Z) (freq_size: Z) (max: Z) (lst: Z) (vals: Z) (cnts: Z) ,
  “ (i = lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l lst_size vals_l cnts_l max ) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (i = lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (search_outer_state_69 input_l lst_size vals_l cnts_l max ) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size )
  **  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
.

Definition p069_search_partial_solve_wit_13 := p069_search_partial_solve_wit_13_pure -> p069_search_partial_solve_wit_13_aux.

Definition p069_search_partial_solve_wit_14_pure := 
forall (input_l: (@list Z)) (cnts_l: (@list Z)) (freq_size: Z) (lst_size: Z) (max: Z) (lst: Z) (cnts: Z) ,
  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntArray.full lst lst_size input_l )
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (cnts <> 0) ”
.

Definition p069_search_partial_solve_wit_14_aux := 
forall (input_l: (@list Z)) (cnts_l: (@list Z)) (freq_size: Z) (lst_size: Z) (max: Z) (lst: Z) (cnts: Z) ,
  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.full lst lst_size input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
|--
  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size) ” 
  &&  “ (0 < lst_size) ” 
  &&  “ (lst_size < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size )
  **  (IntArray.full lst lst_size input_l )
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
Axiom proof_of_p069_search_entail_wit_1 : p069_search_entail_wit_1.
Axiom proof_of_p069_search_entail_wit_2 : p069_search_entail_wit_2.
Axiom proof_of_p069_search_entail_wit_3 : p069_search_entail_wit_3.
Axiom proof_of_p069_search_entail_wit_4 : p069_search_entail_wit_4.
Axiom proof_of_p069_search_entail_wit_5_1 : p069_search_entail_wit_5_1.
Axiom proof_of_p069_search_entail_wit_5_2 : p069_search_entail_wit_5_2.
Axiom proof_of_p069_search_entail_wit_5_3 : p069_search_entail_wit_5_3.
Axiom proof_of_p069_search_entail_wit_6 : p069_search_entail_wit_6.
Axiom proof_of_p069_search_entail_wit_7 : p069_search_entail_wit_7.
Axiom proof_of_p069_search_entail_wit_8_1 : p069_search_entail_wit_8_1.
Axiom proof_of_p069_search_entail_wit_8_2 : p069_search_entail_wit_8_2.
Axiom proof_of_p069_search_entail_wit_9 : p069_search_entail_wit_9.
Axiom proof_of_p069_search_entail_wit_10_1 : p069_search_entail_wit_10_1.
Axiom proof_of_p069_search_entail_wit_10_2 : p069_search_entail_wit_10_2.
Axiom proof_of_p069_search_entail_wit_10_3 : p069_search_entail_wit_10_3.
Axiom proof_of_p069_search_entail_wit_11_1 : p069_search_entail_wit_11_1.
Axiom proof_of_p069_search_entail_wit_11_2 : p069_search_entail_wit_11_2.
Axiom proof_of_p069_search_entail_wit_12 : p069_search_entail_wit_12.
Axiom proof_of_p069_search_entail_wit_13 : p069_search_entail_wit_13.
Axiom proof_of_p069_search_entail_wit_14 : p069_search_entail_wit_14.
Axiom proof_of_p069_search_entail_wit_15 : p069_search_entail_wit_15.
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
