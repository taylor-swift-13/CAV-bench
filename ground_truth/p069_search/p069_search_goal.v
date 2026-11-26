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
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (PreH1 : (0 < lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (input_l)))) (PreH4 : (problem_69_pre input_l )) (PreH5 : (search_int_range_69 input_l )) ,
  ((( &( "freq_size" ) )) # Int  |->_)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (PreH1 : (0 < lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (input_l)))) (PreH4 : (problem_69_pre input_l )) (PreH5 : (search_int_range_69 input_l )) ,
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p069_search_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (PreH1 : (0 < lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (input_l)))) (PreH4 : (problem_69_pre input_l )) (PreH5 : (search_int_range_69 input_l )) ,
  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) ,
  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) ,
  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ False ”
.

Definition p069_search_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) ,
  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ False ”
.

Definition p069_search_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  ((( &( "current" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  ((( &( "has" ) )) # Int  |->_)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "current" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |-> retval_2)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p069_search_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (j: Z) (has: Z) (cnts: Z) (vals: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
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
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (j: Z) (cnts: Z) (vals: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "has" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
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

Definition p069_search_safety_wit_14 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (((Znth (j - 0 ) cnts_l 0) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (j - 0 ) cnts_l 0) + 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (((Znth (j - 0 ) cnts_l 0) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (j - 0 ) cnts_l 0) + 1 )) ”
).

Definition p069_search_safety_wit_14_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (((Znth (j - 0 ) cnts_l 0) + 1 ) <= INT_MAX) ”
.

Definition p069_search_safety_wit_14_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((INT_MIN) <= ((Znth (j - 0 ) cnts_l 0) + 1 )) ”
.

Definition p069_search_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current <> (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg vals 0 freq_size vals_l )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p069_search_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : (freq_size = (Zlength (vals_l)))) (PreH19 : (freq_size = (Zlength (cnts_l)))) (PreH20 : (has = 1)) (PreH21 : ((-1) <= max)) (PreH22 : (max < INT_MAX)) (PreH23 : (search_inner_to_outer_69 input_l i vals_l cnts_l has max )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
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

Definition p069_search_safety_wit_19 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : (freq_size = (Zlength (vals_l)))) (PreH19 : (freq_size = (Zlength (cnts_l)))) (PreH20 : (has = 0)) (PreH21 : ((-1) <= max)) (PreH22 : (max < INT_MAX)) (PreH23 : (search_inner_to_outer_69 input_l i vals_l cnts_l has max )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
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

Definition p069_search_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (has = 0)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : (freq_size < lst_size_pre)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 1)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_to_outer_69 input_l i vals_l cnts_l has max )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (has <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : (freq_size < lst_size_pre)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_to_outer_69 input_l i vals_l cnts_l has max )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ False ”
.

Definition p069_search_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (freq_size < lst_size_pre)) (PreH16 : ((freq_size + 1 ) = (Zlength (vals_l)))) (PreH17 : (freq_size = (Zlength (cnts_l)))) (PreH18 : ((-1) <= max)) (PreH19 : (max < INT_MAX)) (PreH20 : (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_23 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (freq_size < lst_size_pre)) (PreH16 : ((freq_size + 1 ) = (Zlength (vals_l)))) (PreH17 : (freq_size = (Zlength (cnts_l)))) (PreH18 : ((-1) <= max)) (PreH19 : (max < INT_MAX)) (PreH20 : (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  “ ((freq_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (freq_size + 1 )) ”
.

Definition p069_search_safety_wit_24 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (freq_size < lst_size_pre)) (PreH16 : ((freq_size + 1 ) = (Zlength (vals_l)))) (PreH17 : (freq_size = (Zlength (cnts_l)))) (PreH18 : ((-1) <= max)) (PreH19 : (max < INT_MAX)) (PreH20 : (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_25 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (freq_size < lst_size_pre)) (PreH16 : ((freq_size + 1 ) = (Zlength (vals_l)))) (PreH17 : (freq_size = (Zlength (cnts_l)))) (PreH18 : ((-1) <= max)) (PreH19 : (max < INT_MAX)) (PreH20 : (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p069_search_safety_wit_26 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (freq_size < lst_size_pre)) (PreH16 : ((freq_size + 1 ) = (Zlength (vals_l)))) (PreH17 : (freq_size = (Zlength (cnts_l)))) (PreH18 : ((-1) <= max)) (PreH19 : (max < INT_MAX)) (PreH20 : (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_27 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (max = (-1))) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : ((freq_size + 1 ) = (Zlength (vals_l)))) (PreH18 : (freq_size = (Zlength (cnts_l)))) (PreH19 : ((-1) <= max)) (PreH20 : (max < INT_MAX)) (PreH21 : (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_28 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (current = 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l)))) (PreH19 : (freq_size = (Zlength (cnts_l)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> (freq_size + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p069_search_safety_wit_29 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (j: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= (i + 1 ))) (PreH15 : (freq_size = (Zlength (vals_l)))) (PreH16 : (freq_size = (Zlength (cnts_l)))) (PreH17 : ((-1) <= max)) (PreH18 : (max < INT_MAX)) (PreH19 : (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p069_search_entail_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  (IntArray.undef_full retval_2 lst_size_pre )
  **  (IntArray.undef_full retval lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (vals_l))) ” 
  &&  “ (0 = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < INT_MAX) ” 
  &&  “ (search_outer_state_69 input_l 0 vals_l cnts_l (-1) ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg retval 0 0 vals_l )
  **  (IntArray.undef_seg retval 0 lst_size_pre )
  **  (IntArray.seg retval_2 0 0 cnts_l )
  **  (IntArray.undef_seg retval_2 0 lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  TT && emp 
|--
  “ (search_outer_state_69 input_l 0 (@nil Z) (@nil Z) (-1) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p069_search_entail_wit_1_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  (search_outer_state_69 input_l 0 (@nil Z) (@nil Z) (-1) )
.

Definition p069_search_entail_wit_1_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p069_search_entail_wit_1_split_goal_3 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p069_search_entail_wit_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l_2)))) (PreH14 : (freq_size = (Zlength (cnts_l_2)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l_2 cnts_l_2 max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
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
  &&  “ ((Znth i input_l 0) = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < (Znth i input_l 0)) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i 0 vals_l cnts_l 0 max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l_2)))) (PreH14 : (freq_size = (Zlength (cnts_l_2)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l_2 cnts_l_2 max )) ,
  TT && emp 
|--
  “ (search_inner_state_69 input_l i 0 vals_l_2 cnts_l_2 0 max ) ” 
  &&  “ ((Znth i input_l 0) < INT_MAX) ” 
  &&  “ (0 < (Znth i input_l 0)) ”
  &&  emp
).

Definition p069_search_entail_wit_2_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l_2)))) (PreH14 : (freq_size = (Zlength (cnts_l_2)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l_2 cnts_l_2 max )) ,
  (search_inner_state_69 input_l i 0 vals_l_2 cnts_l_2 0 max )
.

Definition p069_search_entail_wit_2_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l_2)))) (PreH14 : (freq_size = (Zlength (cnts_l_2)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l_2 cnts_l_2 max )) ,
  ((Znth i input_l 0) < INT_MAX)
.

Definition p069_search_entail_wit_2_split_goal_3 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l_2)))) (PreH14 : (freq_size = (Zlength (cnts_l_2)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l_2 cnts_l_2 max )) ,
  (0 < (Znth i input_l 0))
.

Definition p069_search_entail_wit_3_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (j >= freq_size)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= j)) (PreH15 : (j <= freq_size)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size <= i)) (PreH18 : (freq_size = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : (has = 0)) (PreH21 : ((-1) <= max)) (PreH22 : (max < INT_MAX)) (PreH23 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (j >= freq_size)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= j)) (PreH15 : (j <= freq_size)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size <= i)) (PreH18 : (freq_size = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : (has = 0)) (PreH21 : ((-1) <= max)) (PreH22 : (max < INT_MAX)) (PreH23 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  TT && emp 
|--
  “ (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 0 max ) ”
  &&  emp
).

Definition p069_search_entail_wit_3_1_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (j >= freq_size)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= j)) (PreH15 : (j <= freq_size)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size <= i)) (PreH18 : (freq_size = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : (has = 0)) (PreH21 : ((-1) <= max)) (PreH22 : (max < INT_MAX)) (PreH23 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 0 max )
.

Definition p069_search_entail_wit_3_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : ((Znth (j - 0 ) vals_l 0) > max)) (PreH2 : ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) >= (Znth (j - 0 ) vals_l 0))) (PreH3 : (current = (Znth (j - 0 ) vals_l 0))) (PreH4 : (j < freq_size)) (PreH5 : (vals <> 0)) (PreH6 : (cnts <> 0)) (PreH7 : (0 < lst_size_pre)) (PreH8 : (lst_size_pre < INT_MAX)) (PreH9 : (lst_size_pre = (Zlength (input_l)))) (PreH10 : (problem_69_pre input_l )) (PreH11 : (search_int_range_69 input_l )) (PreH12 : (current = (Znth (i) (input_l) (0)))) (PreH13 : (0 < current)) (PreH14 : (current < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < lst_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= freq_size)) (PreH19 : (0 <= freq_size)) (PreH20 : (freq_size <= i)) (PreH21 : (freq_size = (Zlength (vals_l)))) (PreH22 : (freq_size = (Zlength (cnts_l_2)))) (PreH23 : (has = 0)) (PreH24 : ((-1) <= max)) (PreH25 : (max < INT_MAX)) (PreH26 : (search_inner_state_69 input_l i j vals_l cnts_l_2 has max )) ,
  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l_2: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((-1) <= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ ((Znth (j - 0 ) vals_l 0) < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l_2 cnts_l 1 (Znth (j - 0 ) vals_l 0) ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : ((Znth (j - 0 ) vals_l 0) > max)) (PreH2 : ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) >= (Znth (j - 0 ) vals_l 0))) (PreH3 : (current = (Znth (j - 0 ) vals_l 0))) (PreH4 : (j < freq_size)) (PreH5 : (vals <> 0)) (PreH6 : (cnts <> 0)) (PreH7 : (0 < lst_size_pre)) (PreH8 : (lst_size_pre < INT_MAX)) (PreH9 : (lst_size_pre = (Zlength (input_l)))) (PreH10 : (problem_69_pre input_l )) (PreH11 : (search_int_range_69 input_l )) (PreH12 : (current = (Znth (i) (input_l) (0)))) (PreH13 : (0 < current)) (PreH14 : (current < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < lst_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= freq_size)) (PreH19 : (0 <= freq_size)) (PreH20 : (freq_size <= i)) (PreH21 : (freq_size = (Zlength (vals_l)))) (PreH22 : (freq_size = (Zlength (cnts_l_2)))) (PreH23 : (has = 0)) (PreH24 : ((-1) <= max)) (PreH25 : (max < INT_MAX)) (PreH26 : (search_inner_state_69 input_l i j vals_l cnts_l_2 has max )) ,
  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
|--
  EX (cnts_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ ((Znth (j - 0 ) vals_l 0) < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l 1 (Znth (j - 0 ) vals_l 0) ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_l )
).

Definition p069_search_entail_wit_3_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) < (Znth (j - 0 ) vals_l_2 0))) (PreH2 : (current = (Znth (j - 0 ) vals_l_2 0))) (PreH3 : (j < freq_size)) (PreH4 : (vals <> 0)) (PreH5 : (cnts <> 0)) (PreH6 : (0 < lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (problem_69_pre input_l )) (PreH10 : (search_int_range_69 input_l )) (PreH11 : (current = (Znth (i) (input_l) (0)))) (PreH12 : (0 < current)) (PreH13 : (current < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= freq_size)) (PreH18 : (0 <= freq_size)) (PreH19 : (freq_size <= i)) (PreH20 : (freq_size = (Zlength (vals_l_2)))) (PreH21 : (freq_size = (Zlength (cnts_l_2)))) (PreH22 : (has = 0)) (PreH23 : ((-1) <= max)) (PreH24 : (max < INT_MAX)) (PreH25 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l 1 max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) < (Znth (j - 0 ) vals_l_2 0))) (PreH2 : (current = (Znth (j - 0 ) vals_l_2 0))) (PreH3 : (j < freq_size)) (PreH4 : (vals <> 0)) (PreH5 : (cnts <> 0)) (PreH6 : (0 < lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (problem_69_pre input_l )) (PreH10 : (search_int_range_69 input_l )) (PreH11 : (current = (Znth (i) (input_l) (0)))) (PreH12 : (0 < current)) (PreH13 : (current < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= freq_size)) (PreH18 : (0 <= freq_size)) (PreH19 : (freq_size <= i)) (PreH20 : (freq_size = (Zlength (vals_l_2)))) (PreH21 : (freq_size = (Zlength (cnts_l_2)))) (PreH22 : (has = 0)) (PreH23 : ((-1) <= max)) (PreH24 : (max < INT_MAX)) (PreH25 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
|--
  EX (cnts_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l_2 cnts_l 1 max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_l )
).

Definition p069_search_entail_wit_3_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : ((Znth (j - 0 ) vals_l_2 0) <= max)) (PreH2 : ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) >= (Znth (j - 0 ) vals_l_2 0))) (PreH3 : (current = (Znth (j - 0 ) vals_l_2 0))) (PreH4 : (j < freq_size)) (PreH5 : (vals <> 0)) (PreH6 : (cnts <> 0)) (PreH7 : (0 < lst_size_pre)) (PreH8 : (lst_size_pre < INT_MAX)) (PreH9 : (lst_size_pre = (Zlength (input_l)))) (PreH10 : (problem_69_pre input_l )) (PreH11 : (search_int_range_69 input_l )) (PreH12 : (current = (Znth (i) (input_l) (0)))) (PreH13 : (0 < current)) (PreH14 : (current < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < lst_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= freq_size)) (PreH19 : (0 <= freq_size)) (PreH20 : (freq_size <= i)) (PreH21 : (freq_size = (Zlength (vals_l_2)))) (PreH22 : (freq_size = (Zlength (cnts_l_2)))) (PreH23 : (has = 0)) (PreH24 : ((-1) <= max)) (PreH25 : (max < INT_MAX)) (PreH26 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (1 = 1) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l 1 max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : ((Znth (j - 0 ) vals_l_2 0) <= max)) (PreH2 : ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) 0) >= (Znth (j - 0 ) vals_l_2 0))) (PreH3 : (current = (Znth (j - 0 ) vals_l_2 0))) (PreH4 : (j < freq_size)) (PreH5 : (vals <> 0)) (PreH6 : (cnts <> 0)) (PreH7 : (0 < lst_size_pre)) (PreH8 : (lst_size_pre < INT_MAX)) (PreH9 : (lst_size_pre = (Zlength (input_l)))) (PreH10 : (problem_69_pre input_l )) (PreH11 : (search_int_range_69 input_l )) (PreH12 : (current = (Znth (i) (input_l) (0)))) (PreH13 : (0 < current)) (PreH14 : (current < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < lst_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= freq_size)) (PreH19 : (0 <= freq_size)) (PreH20 : (freq_size <= i)) (PreH21 : (freq_size = (Zlength (vals_l_2)))) (PreH22 : (freq_size = (Zlength (cnts_l_2)))) (PreH23 : (has = 0)) (PreH24 : ((-1) <= max)) (PreH25 : (max < INT_MAX)) (PreH26 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l_2 0) + 1 )) (cnts_l_2)) )
|--
  EX (cnts_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l_2))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l_2 cnts_l 1 max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_l )
).

Definition p069_search_entail_wit_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current <> (Znth (j - 0 ) vals_l_2 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l_2)))) (PreH20 : (freq_size = (Zlength (cnts_l_2)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i (j + 1 ) vals_l cnts_l has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current <> (Znth (j - 0 ) vals_l_2 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l_2)))) (PreH20 : (freq_size = (Zlength (cnts_l_2)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  TT && emp 
|--
  “ (search_inner_state_69 input_l i (j + 1 ) vals_l_2 cnts_l_2 0 max ) ”
  &&  emp
).

Definition p069_search_entail_wit_4_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l_2: (@list Z)) (vals_l_2: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current <> (Znth (j - 0 ) vals_l_2 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l_2)))) (PreH20 : (freq_size = (Zlength (cnts_l_2)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l_2 cnts_l_2 has max )) ,
  (search_inner_state_69 input_l i (j + 1 ) vals_l_2 cnts_l_2 0 max )
.

Definition p069_search_entail_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (has = 0)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : (freq_size < lst_size_pre)) (PreH19 : (freq_size = (Zlength (vals_l_2)))) (PreH20 : (freq_size = (Zlength (cnts_l_2)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l has max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size (freq_size + 1 ) )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size (freq_size + 1 ) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
.

Definition p069_search_entail_wit_6 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : (freq_size = (Zlength (vals_l_2)))) (PreH18 : (freq_size = (Zlength (cnts_l_2)))) (PreH19 : (has = 0)) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max )) ,
  (IntArray.seg vals 0 (freq_size + 1 ) (app (vals_l_2) ((cons (current) ((@nil Z))))) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
  **  (IntArray.undef_seg cnts freq_size (freq_size + 1 ) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : (freq_size = (Zlength (vals_l_2)))) (PreH18 : (freq_size = (Zlength (cnts_l_2)))) (PreH19 : (has = 0)) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max )) ,
  TT && emp 
|--
  “ (search_after_val_write_69 input_l i (app (vals_l_2) ((cons (current) ((@nil Z))))) cnts_l_2 max current freq_size ) ” 
  &&  “ ((freq_size + 1 ) = (Zlength ((app (vals_l_2) ((cons (current) ((@nil Z)))))))) ”
  &&  emp
).

Definition p069_search_entail_wit_6_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : (freq_size = (Zlength (vals_l_2)))) (PreH18 : (freq_size = (Zlength (cnts_l_2)))) (PreH19 : (has = 0)) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max )) ,
  (search_after_val_write_69 input_l i (app (vals_l_2) ((cons (current) ((@nil Z))))) cnts_l_2 max current freq_size )
.

Definition p069_search_entail_wit_6_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : (freq_size = (Zlength (vals_l_2)))) (PreH18 : (freq_size = (Zlength (cnts_l_2)))) (PreH19 : (has = 0)) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max )) ,
  ((freq_size + 1 ) = (Zlength ((app (vals_l_2) ((cons (current) ((@nil Z))))))))
.

Definition p069_search_entail_wit_7_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (current = 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_l))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= 1) ” 
  &&  “ (1 < INT_MAX) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_l cnts_l 1 (Znth (i) (input_l) (0)) (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_l )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (current = 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  TT && emp 
|--
  “ (search_outer_add_new_69 input_l i vals_l_2 (app (cnts_l_2) ((cons (1) ((@nil Z))))) 1 current (freq_size + 1 ) 1 ) ” 
  &&  “ ((freq_size + 1 ) = (Zlength ((app (cnts_l_2) ((cons (1) ((@nil Z)))))))) ”
  &&  emp
).

Definition p069_search_entail_wit_7_1_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (current = 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  (search_outer_add_new_69 input_l i vals_l_2 (app (cnts_l_2) ((cons (1) ((@nil Z))))) 1 current (freq_size + 1 ) 1 )
.

Definition p069_search_entail_wit_7_1_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (current = 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  ((freq_size + 1 ) = (Zlength ((app (cnts_l_2) ((cons (1) ((@nil Z))))))))
.

Definition p069_search_entail_wit_7_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (max <> (-1))) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH18 : (freq_size = (Zlength (cnts_l_2)))) (PreH19 : ((-1) <= max)) (PreH20 : (max < INT_MAX)) (PreH21 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_l))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_l cnts_l max (Znth (i) (input_l) (0)) (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_l )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (max <> (-1))) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH18 : (freq_size = (Zlength (cnts_l_2)))) (PreH19 : ((-1) <= max)) (PreH20 : (max < INT_MAX)) (PreH21 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  TT && emp 
|--
  “ (search_outer_add_new_69 input_l i vals_l_2 (app (cnts_l_2) ((cons (1) ((@nil Z))))) max current (freq_size + 1 ) 1 ) ” 
  &&  “ ((freq_size + 1 ) = (Zlength ((app (cnts_l_2) ((cons (1) ((@nil Z)))))))) ”
  &&  emp
).

Definition p069_search_entail_wit_7_2_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (max <> (-1))) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH18 : (freq_size = (Zlength (cnts_l_2)))) (PreH19 : ((-1) <= max)) (PreH20 : (max < INT_MAX)) (PreH21 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  (search_outer_add_new_69 input_l i vals_l_2 (app (cnts_l_2) ((cons (1) ((@nil Z))))) max current (freq_size + 1 ) 1 )
.

Definition p069_search_entail_wit_7_2_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (max <> (-1))) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH18 : (freq_size = (Zlength (cnts_l_2)))) (PreH19 : ((-1) <= max)) (PreH20 : (max < INT_MAX)) (PreH21 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  ((freq_size + 1 ) = (Zlength ((app (cnts_l_2) ((cons (1) ((@nil Z))))))))
.

Definition p069_search_entail_wit_7_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (current <> 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  (IntArray.seg cnts 0 (freq_size + 1 ) (app (cnts_l_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l_2 )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
|--
  EX (cnts_l: (@list Z))  (vals_l: (@list Z)) ,
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (freq_size + 1 )) ” 
  &&  “ ((freq_size + 1 ) <= (i + 1 )) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_l))) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_outer_add_new_69 input_l i vals_l cnts_l max (Znth (i) (input_l) (0)) (freq_size + 1 ) 1 ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 (freq_size + 1 ) cnts_l )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (current <> 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  TT && emp 
|--
  “ (search_outer_add_new_69 input_l i vals_l_2 (app (cnts_l_2) ((cons (1) ((@nil Z))))) (-1) current (freq_size + 1 ) 1 ) ” 
  &&  “ ((freq_size + 1 ) = (Zlength ((app (cnts_l_2) ((cons (1) ((@nil Z)))))))) ”
  &&  emp
).

Definition p069_search_entail_wit_7_3_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (current <> 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  (search_outer_add_new_69 input_l i vals_l_2 (app (cnts_l_2) ((cons (1) ((@nil Z))))) (-1) current (freq_size + 1 ) 1 )
.

Definition p069_search_entail_wit_7_3_split_goal_2 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (current <> 1)) (PreH2 : (max = (-1))) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size <= i)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : ((freq_size + 1 ) = (Zlength (vals_l_2)))) (PreH19 : (freq_size = (Zlength (cnts_l_2)))) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_after_val_write_69 input_l i vals_l_2 cnts_l_2 max current freq_size )) ,
  ((freq_size + 1 ) = (Zlength ((app (cnts_l_2) ((cons (1) ((@nil Z))))))))
.

Definition p069_search_entail_wit_8_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= (i + 1 ))) (PreH15 : (freq_size = (Zlength (vals_l_2)))) (PreH16 : (freq_size = (Zlength (cnts_l_2)))) (PreH17 : ((-1) <= max)) (PreH18 : (max < INT_MAX)) (PreH19 : (search_outer_add_new_69 input_l i vals_l_2 cnts_l_2 max (Znth (i) (input_l) (0)) freq_size 1 )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= (i + 1 ))) (PreH15 : (freq_size = (Zlength (vals_l_2)))) (PreH16 : (freq_size = (Zlength (cnts_l_2)))) (PreH17 : ((-1) <= max)) (PreH18 : (max < INT_MAX)) (PreH19 : (search_outer_add_new_69 input_l i vals_l_2 cnts_l_2 max (Znth (i) (input_l) (0)) freq_size 1 )) ,
  TT && emp 
|--
  “ (search_outer_state_69 input_l (i + 1 ) vals_l_2 cnts_l_2 max ) ”
  &&  emp
).

Definition p069_search_entail_wit_8_1_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= (i + 1 ))) (PreH15 : (freq_size = (Zlength (vals_l_2)))) (PreH16 : (freq_size = (Zlength (cnts_l_2)))) (PreH17 : ((-1) <= max)) (PreH18 : (max < INT_MAX)) (PreH19 : (search_outer_add_new_69 input_l i vals_l_2 cnts_l_2 max (Znth (i) (input_l) (0)) freq_size 1 )) ,
  (search_outer_state_69 input_l (i + 1 ) vals_l_2 cnts_l_2 max )
.

Definition p069_search_entail_wit_8_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (has <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : (freq_size < lst_size_pre)) (PreH19 : (freq_size = (Zlength (vals_l_2)))) (PreH20 : (freq_size = (Zlength (cnts_l_2)))) (PreH21 : (has = 1)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (has <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : (freq_size < lst_size_pre)) (PreH19 : (freq_size = (Zlength (vals_l_2)))) (PreH20 : (freq_size = (Zlength (cnts_l_2)))) (PreH21 : (has = 1)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max )) ,
  TT && emp 
|--
  “ (search_outer_state_69 input_l (i + 1 ) vals_l_2 cnts_l_2 max ) ”
  &&  emp
).

Definition p069_search_entail_wit_8_2_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (has <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= freq_size)) (PreH15 : (freq_size <= i)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size < lst_size_pre)) (PreH18 : (freq_size < lst_size_pre)) (PreH19 : (freq_size = (Zlength (vals_l_2)))) (PreH20 : (freq_size = (Zlength (cnts_l_2)))) (PreH21 : (has = 1)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_to_outer_69 input_l i vals_l_2 cnts_l_2 has max )) ,
  (search_outer_state_69 input_l (i + 1 ) vals_l_2 cnts_l_2 max )
.

Definition p069_search_entail_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l_2: (@list Z)) (cnts_l_2: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= (i + 1 ))) (PreH15 : (freq_size = (Zlength (vals_l_2)))) (PreH16 : (freq_size = (Zlength (cnts_l_2)))) (PreH17 : ((-1) <= max)) (PreH18 : (max < INT_MAX)) (PreH19 : (search_outer_state_69 input_l (i + 1 ) vals_l_2 cnts_l_2 max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l_2 )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l_2 )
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
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= (i + 1 )) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_outer_state_69 input_l (i + 1 ) vals_l cnts_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_return_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (problem_69_spec input_l max ) ”
  &&  (IntArray.full lst_pre lst_size_pre input_l )
) \/
(
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  TT && emp 
|--
  “ (problem_69_spec input_l max ) ”
  &&  emp
).

Definition p069_search_return_wit_1_split_goal_1 := 
forall (lst_size_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  (problem_69_spec input_l max )
.

Definition p069_search_partial_solve_wit_1_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (PreH1 : (0 < lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (input_l)))) (PreH4 : (problem_69_pre input_l )) (PreH5 : (search_int_range_69 input_l )) ,
  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p069_search_partial_solve_wit_1_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (PreH1 : (0 < lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (input_l)))) (PreH4 : (problem_69_pre input_l )) (PreH5 : (search_int_range_69 input_l )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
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
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 < lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (input_l)))) (PreH5 : (problem_69_pre input_l )) (PreH6 : (search_int_range_69 input_l )) ,
  (IntArray.undef_full retval lst_size_pre )
  **  ((( &( "max" ) )) # Int  |-> (-1))
  **  ((( &( "freq_size" ) )) # Int  |-> 0)
  **  ((( &( "cnts" ) )) # Ptr  |->_)
  **  ((( &( "vals" ) )) # Ptr  |-> retval)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre input_l )
|--
  “ (lst_size_pre >= 0) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition p069_search_partial_solve_wit_2_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 < lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (input_l)))) (PreH5 : (problem_69_pre input_l )) (PreH6 : (search_int_range_69 input_l )) ,
  (IntArray.undef_full retval lst_size_pre )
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
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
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
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (((lst_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (j < freq_size)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (current = (Znth (i) (input_l) (0)))) (PreH10 : (0 < current)) (PreH11 : (current < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= j)) (PreH15 : (j <= freq_size)) (PreH16 : (0 <= freq_size)) (PreH17 : (freq_size <= i)) (PreH18 : (freq_size = (Zlength (vals_l)))) (PreH19 : (freq_size = (Zlength (cnts_l)))) (PreH20 : (has = 0)) (PreH21 : ((-1) <= max)) (PreH22 : (max < INT_MAX)) (PreH23 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((vals + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) vals_l 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (current = (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((cnts + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) cnts_l 0))
  **  (IntArray.missing_i cnts j 0 freq_size cnts_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (current = (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((cnts + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i cnts j 0 freq_size cnts_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (current = (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((cnts + (j * sizeof(INT)))) # Int  |-> (Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0))
  **  (IntArray.missing_i cnts j 0 freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (current = (Znth (j - 0 ) vals_l 0))) (PreH2 : (j < freq_size)) (PreH3 : (vals <> 0)) (PreH4 : (cnts <> 0)) (PreH5 : (0 < lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (input_l)))) (PreH8 : (problem_69_pre input_l )) (PreH9 : (search_int_range_69 input_l )) (PreH10 : (current = (Znth (i) (input_l) (0)))) (PreH11 : (0 < current)) (PreH12 : (current < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size_pre)) (PreH15 : (0 <= j)) (PreH16 : (j <= freq_size)) (PreH17 : (0 <= freq_size)) (PreH18 : (freq_size <= i)) (PreH19 : (freq_size = (Zlength (vals_l)))) (PreH20 : (freq_size = (Zlength (cnts_l)))) (PreH21 : (has = 0)) (PreH22 : ((-1) <= max)) (PreH23 : (max < INT_MAX)) (PreH24 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (current = (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((vals + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) vals_l 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0) >= (Znth (j - 0 ) vals_l 0))) (PreH2 : (current = (Znth (j - 0 ) vals_l 0))) (PreH3 : (j < freq_size)) (PreH4 : (vals <> 0)) (PreH5 : (cnts <> 0)) (PreH6 : (0 < lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (input_l)))) (PreH9 : (problem_69_pre input_l )) (PreH10 : (search_int_range_69 input_l )) (PreH11 : (current = (Znth (i) (input_l) (0)))) (PreH12 : (0 < current)) (PreH13 : (current < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= freq_size)) (PreH18 : (0 <= freq_size)) (PreH19 : (freq_size <= i)) (PreH20 : (freq_size = (Zlength (vals_l)))) (PreH21 : (freq_size = (Zlength (cnts_l)))) (PreH22 : (has = 0)) (PreH23 : ((-1) <= max)) (PreH24 : (max < INT_MAX)) (PreH25 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0) >= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (current = (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((vals + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) vals_l 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (has: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (j: Z) (i: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : ((Znth (j - 0 ) vals_l 0) > max)) (PreH2 : ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0) >= (Znth (j - 0 ) vals_l 0))) (PreH3 : (current = (Znth (j - 0 ) vals_l 0))) (PreH4 : (j < freq_size)) (PreH5 : (vals <> 0)) (PreH6 : (cnts <> 0)) (PreH7 : (0 < lst_size_pre)) (PreH8 : (lst_size_pre < INT_MAX)) (PreH9 : (lst_size_pre = (Zlength (input_l)))) (PreH10 : (problem_69_pre input_l )) (PreH11 : (search_int_range_69 input_l )) (PreH12 : (current = (Znth (i) (input_l) (0)))) (PreH13 : (0 < current)) (PreH14 : (current < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < lst_size_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= freq_size)) (PreH19 : (0 <= freq_size)) (PreH20 : (freq_size <= i)) (PreH21 : (freq_size = (Zlength (vals_l)))) (PreH22 : (freq_size = (Zlength (cnts_l)))) (PreH23 : (has = 0)) (PreH24 : ((-1) <= max)) (PreH25 : (max < INT_MAX)) (PreH26 : (search_inner_state_69 input_l i j vals_l cnts_l has max )) ,
  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ ((Znth (j - 0 ) vals_l 0) > max) ” 
  &&  “ ((Znth j (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) 0) >= (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (current = (Znth (j - 0 ) vals_l 0)) ” 
  &&  “ (j < freq_size) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= freq_size) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_state_69 input_l i j vals_l cnts_l has max ) ”
  &&  (((vals + (j * sizeof(INT)))) # Int  |-> (Znth (j - 0 ) vals_l 0))
  **  (IntArray.missing_i vals j 0 freq_size vals_l )
  **  (IntArray.full cnts freq_size (replace_Znth (j) (((Znth (j - 0 ) cnts_l 0) + 1 )) (cnts_l)) )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (has: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (0 <= freq_size)) (PreH16 : (freq_size < lst_size_pre)) (PreH17 : (freq_size = (Zlength (vals_l)))) (PreH18 : (freq_size = (Zlength (cnts_l)))) (PreH19 : (has = 0)) (PreH20 : ((-1) <= max)) (PreH21 : (max < INT_MAX)) (PreH22 : (search_inner_to_outer_69 input_l i vals_l cnts_l has max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size (freq_size + 1 ) )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size (freq_size + 1 ) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (has = 0) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_inner_to_outer_69 input_l i vals_l cnts_l has max ) ”
  &&  (((vals + (freq_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size (freq_size + 1 ) )
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
.

Definition p069_search_partial_solve_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (vals_l: (@list Z)) (cnts_l: (@list Z)) (vals: Z) (cnts: Z) (current: Z) (i: Z) (freq_size: Z) (max: Z) (PreH1 : (vals <> 0)) (PreH2 : (cnts <> 0)) (PreH3 : (0 < lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (input_l)))) (PreH6 : (problem_69_pre input_l )) (PreH7 : (search_int_range_69 input_l )) (PreH8 : (current = (Znth (i) (input_l) (0)))) (PreH9 : (0 < current)) (PreH10 : (current < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= freq_size)) (PreH14 : (freq_size <= i)) (PreH15 : (freq_size < lst_size_pre)) (PreH16 : ((freq_size + 1 ) = (Zlength (vals_l)))) (PreH17 : (freq_size = (Zlength (cnts_l)))) (PreH18 : ((-1) <= max)) (PreH19 : (max < INT_MAX)) (PreH20 : (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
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
  &&  “ (current = (Znth (i) (input_l) (0))) ” 
  &&  “ (0 < current) ” 
  &&  “ (current < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size < lst_size_pre) ” 
  &&  “ ((freq_size + 1 ) = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_after_val_write_69 input_l i vals_l cnts_l max current freq_size ) ”
  &&  (((cnts + (freq_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg cnts (freq_size + 1 ) lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 (freq_size + 1 ) vals_l )
  **  (IntArray.undef_seg vals (freq_size + 1 ) lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
.

Definition p069_search_partial_solve_wit_13_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (j: Z) (has: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ”
.

Definition p069_search_partial_solve_wit_13_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (vals <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (IntArray.seg vals 0 freq_size vals_l )
  **  (IntArray.undef_seg vals freq_size lst_size_pre )
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
.

Definition p069_search_partial_solve_wit_13 := p069_search_partial_solve_wit_13_pure -> p069_search_partial_solve_wit_13_aux.

Definition p069_search_partial_solve_wit_14_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (j: Z) (has: Z) (current: Z) (cnts: Z) (vals: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "cnts" ) )) # Ptr  |-> cnts)
  **  ((( &( "current" ) )) # Int  |-> current)
  **  ((( &( "has" ) )) # Int  |-> has)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "freq_size" ) )) # Int  |-> freq_size)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (cnts <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ”
.

Definition p069_search_partial_solve_wit_14_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (input_l: (@list Z)) (max: Z) (cnts_l: (@list Z)) (vals_l: (@list Z)) (freq_size: Z) (i: Z) (cnts: Z) (vals: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (vals <> 0)) (PreH3 : (cnts <> 0)) (PreH4 : (0 < lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (input_l)))) (PreH7 : (problem_69_pre input_l )) (PreH8 : (search_int_range_69 input_l )) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (0 <= freq_size)) (PreH12 : (freq_size <= i)) (PreH13 : (freq_size = (Zlength (vals_l)))) (PreH14 : (freq_size = (Zlength (cnts_l)))) (PreH15 : ((-1) <= max)) (PreH16 : (max < INT_MAX)) (PreH17 : (search_outer_state_69 input_l i vals_l cnts_l max )) ,
  (IntArray.full lst_pre lst_size_pre input_l )
  **  (IntArray.seg cnts 0 freq_size cnts_l )
  **  (IntArray.undef_seg cnts freq_size lst_size_pre )
|--
  “ (cnts <> 0) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= lst_size_pre) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ (i >= lst_size_pre) ” 
  &&  “ (vals <> 0) ” 
  &&  “ (cnts <> 0) ” 
  &&  “ (0 < lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_69_pre input_l ) ” 
  &&  “ (search_int_range_69 input_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (0 <= freq_size) ” 
  &&  “ (freq_size <= i) ” 
  &&  “ (freq_size = (Zlength (vals_l))) ” 
  &&  “ (freq_size = (Zlength (cnts_l))) ” 
  &&  “ ((-1) <= max) ” 
  &&  “ (max < INT_MAX) ” 
  &&  “ (search_outer_state_69 input_l i vals_l cnts_l max ) ”
  &&  (IntArray.seg cnts 0 freq_size cnts_l )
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
Axiom proof_of_p069_search_entail_wit_1 : p069_search_entail_wit_1.
Axiom proof_of_p069_search_entail_wit_2 : p069_search_entail_wit_2.
Axiom proof_of_p069_search_entail_wit_3_1 : p069_search_entail_wit_3_1.
Axiom proof_of_p069_search_entail_wit_3_2 : p069_search_entail_wit_3_2.
Axiom proof_of_p069_search_entail_wit_3_3 : p069_search_entail_wit_3_3.
Axiom proof_of_p069_search_entail_wit_3_4 : p069_search_entail_wit_3_4.
Axiom proof_of_p069_search_entail_wit_4 : p069_search_entail_wit_4.
Axiom proof_of_p069_search_entail_wit_5 : p069_search_entail_wit_5.
Axiom proof_of_p069_search_entail_wit_6 : p069_search_entail_wit_6.
Axiom proof_of_p069_search_entail_wit_7_1 : p069_search_entail_wit_7_1.
Axiom proof_of_p069_search_entail_wit_7_2 : p069_search_entail_wit_7_2.
Axiom proof_of_p069_search_entail_wit_7_3 : p069_search_entail_wit_7_3.
Axiom proof_of_p069_search_entail_wit_8_1 : p069_search_entail_wit_8_1.
Axiom proof_of_p069_search_entail_wit_8_2 : p069_search_entail_wit_8_2.
Axiom proof_of_p069_search_entail_wit_9 : p069_search_entail_wit_9.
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
