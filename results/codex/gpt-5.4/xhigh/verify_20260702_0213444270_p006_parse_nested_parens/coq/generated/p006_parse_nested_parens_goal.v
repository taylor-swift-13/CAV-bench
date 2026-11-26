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
Require Import string_bridge.
Require Import p006_parse_nested_parens.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
Require Import string_strategy_goal.
Require Import string_strategy_proof.

(*----- Function write_output_value -----*)

Definition write_output_value_return_wit_1 := 
forall (value_pre: Z) (idx_pre: Z) (len_pre: Z) (data_pre: Z) (prefix: (@list Z)) ,
  “ (0 <= len_pre) ” 
  &&  “ (len_pre < INT_MAX) ” 
  &&  “ (0 <= idx_pre) ” 
  &&  “ (idx_pre < len_pre) ” 
  &&  “ (0 <= value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ ((Zlength (prefix)) = idx_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (prefix)))) -> ((0 <= (Znth (k) (prefix) (0))) /\ ((Znth (k) (prefix) (0)) < INT_MAX))) ”
  &&  (IntArray.seg data_pre 0 (idx_pre + 1 ) (app (prefix) ((cons (value_pre) (nil)))) )
  **  (IntArray.undef_seg data_pre (idx_pre + 1 ) len_pre )
|--
  (IntArray.seg data_pre 0 (idx_pre + 1 ) (app (prefix) ((cons (value_pre) (nil)))) )
  **  (IntArray.undef_seg data_pre (idx_pre + 1 ) len_pre )
.

Definition write_output_value_partial_solve_wit_1 := 
forall (value_pre: Z) (idx_pre: Z) (len_pre: Z) (data_pre: Z) (prefix: (@list Z)) ,
  “ (0 <= len_pre) ” 
  &&  “ (len_pre < INT_MAX) ” 
  &&  “ (0 <= idx_pre) ” 
  &&  “ (idx_pre < len_pre) ” 
  &&  “ (0 <= value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ ((Zlength (prefix)) = idx_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (prefix)))) -> ((0 <= (Znth (k) (prefix) (0))) /\ ((Znth (k) (prefix) (0)) < INT_MAX))) ”
  &&  (IntArray.seg data_pre 0 idx_pre prefix )
  **  (IntArray.undef_seg data_pre idx_pre len_pre )
|--
  “ (0 <= len_pre) ” 
  &&  “ (len_pre < INT_MAX) ” 
  &&  “ (0 <= idx_pre) ” 
  &&  “ (idx_pre < len_pre) ” 
  &&  “ (0 <= value_pre) ” 
  &&  “ (value_pre < INT_MAX) ” 
  &&  “ ((Zlength (prefix)) = idx_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (prefix)))) -> ((0 <= (Znth (k) (prefix) (0))) /\ ((Znth (k) (prefix) (0)) < INT_MAX))) ”
  &&  (((data_pre + (idx_pre * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data_pre (idx_pre + 1 ) len_pre )
  **  (IntArray.seg data_pre 0 idx_pre prefix )
.

(*----- Function fill_paren_depths -----*)

Definition fill_paren_depths_safety_wit_1 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (store_string paren_string_pre l )
  **  (IntArray.undef_full data_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_2 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "level" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (store_string paren_string_pre l )
  **  (IntArray.undef_full data_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_3 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "max_level" ) )) # Int  |->_)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (store_string paren_string_pre l )
  **  (IntArray.undef_full data_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_4 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "in_group" ) )) # Int  |->_)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (store_string paren_string_pre l )
  **  (IntArray.undef_full data_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_5 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
  **  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (store_string paren_string_pre l )
  **  (IntArray.undef_full data_pre n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_6 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition fill_paren_depths_safety_wit_7 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (i: Z) (in_group: Z) (level: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition fill_paren_depths_safety_wit_8 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (i: Z) (in_group: Z) (level: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fill_paren_depths_safety_wit_9 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (i: Z) (in_group: Z) (level: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_10 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (i: Z) (in_group: Z) (level: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_11 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (i: Z) (in_group: Z) (level: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_12 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fill_paren_depths_safety_wit_13 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition fill_paren_depths_safety_wit_14 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((Znth i (c_string (l)) 0) = 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition fill_paren_depths_safety_wit_15 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((Znth i (c_string (l)) 0) = 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fill_paren_depths_safety_wit_16 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((Znth i (c_string (l)) 0) <> 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fill_paren_depths_safety_wit_17 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition fill_paren_depths_safety_wit_18 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fill_paren_depths_safety_wit_19 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fill_paren_depths_safety_wit_20 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fill_paren_depths_safety_wit_21 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fill_paren_depths_safety_wit_22 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> 1)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
  **  ((( &( "max_level" ) )) # Int  |-> (level + 1 ))
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fill_paren_depths_safety_wit_23 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ (in_group = 0) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fill_paren_depths_safety_wit_24 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (i: Z) (in_group: Z) (level: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "max_level" ) )) # Int  |-> 0)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "in_group" ) )) # Int  |-> 0)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition fill_paren_depths_safety_wit_25 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (in_group: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition fill_paren_depths_safety_wit_26 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (in_group: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "max_level" ) )) # Int  |-> max_level)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "in_group" ) )) # Int  |-> in_group)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fill_paren_depths_entail_wit_1 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.undef_full data_pre n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output (0) (l))) ” 
  &&  “ ((Zlength (output_l)) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + 0 ) <= 0) ” 
  &&  “ (0 = (paren_prefix_in_group (0) (l))) ” 
  &&  “ (0 = (paren_prefix_level (0) (l))) ” 
  &&  “ (0 = (paren_prefix_max (0) (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 0 output_l )
  **  (IntArray.undef_seg data_pre 0 n_pre )
.

Definition fill_paren_depths_entail_wit_2 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (out_size: Z) (i: Z) (output_l: (@list Z)) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (output_l)))) -> ((0 <= (Znth (k_2) (output_l) (0))) /\ ((Znth (k_2) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_entail_wit_3 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (output_l)))) -> ((0 <= (Znth (k_2) (output_l) (0))) /\ ((Znth (k_2) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ (in_group <> 0) ”
  &&  ((( &( "level" ) )) # Int  |-> level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level < INT_MAX) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_entail_wit_4 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (max_level: Z) ,
  “ (0 <= ((string_length (l)) + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level < INT_MAX) ”
  &&  (IntArray.seg data_pre 0 (out_size + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (CharArray.full paren_string_pre ((string_length (l)) + 1 ) (c_string (l)) )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
|--
  EX (level: Z)  (output_l1: (@list Z)) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "level" ) )) # Int  |-> level)
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
.

Definition fill_paren_depths_entail_wit_5_1 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l_2: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (i: Z) (in_group: Z) (level: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l_2) ((cons (max_level) (nil))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ ((Zlength (output_l)) = (out_size + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ (((out_size + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ (0 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (0 = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 (out_size + 1 ) output_l )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
.

Definition fill_paren_depths_entail_wit_5_2 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((Znth i (c_string (l)) 0) = 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l_2)) = out_size) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (output_l_2)))) -> ((0 <= (Znth (k_3) (output_l_2) (0))) /\ ((Znth (k_3) (output_l_2) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ (in_group = 0) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= (i + 1 )) ” 
  &&  “ (in_group = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_entail_wit_5_3 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((level + 1 ) > max_level) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l_2)) = out_size) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (output_l_2)))) -> ((0 <= (Znth (k_3) (output_l_2) (0))) /\ ((Znth (k_3) (output_l_2) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_entail_wit_5_4 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ ((level + 1 ) <= max_level) ” 
  &&  “ ((Znth i (c_string (l)) 0) = 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l_2)) = out_size) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (output_l_2)))) -> ((0 <= (Znth (k_3) (output_l_2) (0))) /\ ((Znth (k_3) (output_l_2) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ ((level + 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_entail_wit_5_5 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ (level > 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l_2)) = out_size) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (output_l_2)))) -> ((0 <= (Znth (k_3) (output_l_2) (0))) /\ ((Znth (k_3) (output_l_2) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ ((level - 1 ) = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= (level - 1 )) ” 
  &&  “ ((level - 1 ) <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_entail_wit_5_6 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (level: Z) (max_level: Z) ,
  “ (level <= 0) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 40) ” 
  &&  “ ((Znth i (c_string (l)) 0) <> 32) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l_2)) = out_size) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (output_l_2)))) -> ((0 <= (Znth (k_3) (output_l_2) (0))) /\ ((Znth (k_3) (output_l_2) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output ((i + 1 )) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= (i + 1 )) ” 
  &&  “ (1 = (paren_prefix_in_group ((i + 1 )) (l))) ” 
  &&  “ (level = (paren_prefix_level ((i + 1 )) (l))) ” 
  &&  “ (max_level = (paren_prefix_max ((i + 1 )) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_entail_wit_6 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (out_size: Z) (output_l_2: (@list Z)) (i: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_l_2 = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l_2)) = out_size) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (output_l_2)))) -> ((0 <= (Znth (k_2) (output_l_2) (0))) /\ ((Znth (k_2) (output_l_2) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ (in_group <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (output_l = (paren_prefix_output (n_pre) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (max_level = (paren_prefix_max (n_pre) (l))) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level < INT_MAX) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_entail_wit_7 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (out_size: Z) (in_group: Z) (max_level: Z) (output_l: (@list Z)) ,
  “ (0 <= ((string_length (l)) + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (n_pre) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (max_level = (paren_prefix_max (n_pre) (l))) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level < INT_MAX) ”
  &&  (IntArray.seg data_pre 0 (out_size + 1 ) (app (output_l) ((cons (max_level) (nil)))) )
  **  (CharArray.full paren_string_pre ((string_length (l)) + 1 ) (c_string (l)) )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
|--
  EX (output_l1: (@list Z)) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
.

Definition fill_paren_depths_entail_wit_8_1 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (output_l1: (@list Z)) (max_level: Z) (in_group: Z) (out_size: Z) ,
  “ (output_l1 = (app (output_l) ((cons (max_level) (nil))))) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  (IntArray.seg data_pre 0 (out_size + 1 ) output_l1 )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (store_string paren_string_pre l )
|--
  EX (level: Z) ,
  “ (in_group = (paren_prefix_in_group (n_pre) (l))) ” 
  &&  “ (level = (paren_prefix_level (n_pre) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (n_pre) (l))) ” 
  &&  “ (problem_6_spec l (paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l)))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l))))))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= n_pre) ”
  &&  ((( &( "i" ) )) # Int  |-> n_pre)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 (out_size + 1 ) (paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l)))) )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
.

Definition fill_paren_depths_entail_wit_8_2 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (max_level: Z) (level: Z) (in_group: Z) (out_size: Z) (output_l: (@list Z)) (i: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= in_group) ” 
  &&  “ (in_group <= 1) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ ((out_size + in_group ) <= i) ” 
  &&  “ (in_group = (paren_prefix_in_group (i) (l))) ” 
  &&  “ (level = (paren_prefix_level (i) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= max_level) ” 
  &&  “ (max_level <= i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (in_group = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (in_group = (paren_prefix_in_group (n_pre) (l))) ” 
  &&  “ (level = (paren_prefix_level (n_pre) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (n_pre) (l))) ” 
  &&  “ (problem_6_spec l (paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l)))) ) ” 
  &&  “ (out_size = (Zlength ((paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l))))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n_pre) ”
  &&  ((( &( "i" ) )) # Int  |-> n_pre)
  **  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size (paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l)))) )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_return_wit_1 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (in_group: Z) (level: Z) (max_level: Z) (out_size: Z) ,
  “ (in_group = (paren_prefix_in_group (n_pre) (l))) ” 
  &&  “ (level = (paren_prefix_level (n_pre) (l))) ” 
  &&  “ (max_level = (paren_prefix_max (n_pre) (l))) ” 
  &&  “ (problem_6_spec l (paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l)))) ) ” 
  &&  “ (out_size = (Zlength ((paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l))))))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n_pre) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size (paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l)))) )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (output_l = (paren_final_output ((paren_prefix_output (n_pre) (l))) ((paren_prefix_in_group (n_pre) (l))) ((paren_prefix_max (n_pre) (l))))) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n_pre) ” 
  &&  “ (problem_6_spec l output_l ) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
.

Definition fill_paren_depths_partial_solve_wit_1 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (output_l: (@list Z)) (i: Z) (out_size: Z) (in_group: Z) (max_level: Z) ,
  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level < INT_MAX) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (0 <= ((string_length (l)) + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (i) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (max_level = (paren_prefix_max (i) (l))) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level < INT_MAX) ”
  &&  (((data_pre + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (CharArray.full paren_string_pre ((string_length (l)) + 1 ) (c_string (l)) )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (IntArray.seg data_pre 0 out_size output_l )
.

Definition fill_paren_depths_partial_solve_wit_2 := 
forall (data_pre: Z) (n_pre: Z) (paren_string_pre: Z) (l: (@list Z)) (out_size: Z) (in_group: Z) (max_level: Z) (output_l: (@list Z)) ,
  “ (output_l = (paren_prefix_output (n_pre) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (max_level = (paren_prefix_max (n_pre) (l))) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level < INT_MAX) ”
  &&  (store_string paren_string_pre l )
  **  (IntArray.seg data_pre 0 out_size output_l )
  **  (IntArray.undef_seg data_pre out_size n_pre )
|--
  “ (0 <= ((string_length (l)) + 1 )) ” 
  &&  “ (output_l = (paren_prefix_output (n_pre) (l))) ” 
  &&  “ ((Zlength (output_l)) = out_size) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (output_l)))) -> ((0 <= (Znth (k) (output_l) (0))) /\ ((Znth (k) (output_l) (0)) < INT_MAX))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n_pre) ” 
  &&  “ (in_group = 1) ” 
  &&  “ (max_level = (paren_prefix_max (n_pre) (l))) ” 
  &&  “ (0 <= max_level) ” 
  &&  “ (max_level < INT_MAX) ”
  &&  (((data_pre + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (CharArray.full paren_string_pre ((string_length (l)) + 1 ) (c_string (l)) )
  **  (IntArray.undef_seg data_pre (out_size + 1 ) n_pre )
  **  (IntArray.seg data_pre 0 out_size output_l )
.

(*----- Function p006_parse_nested_parens -----*)

Definition p006_parse_nested_parens_entail_wit_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (IntArray.undef_full retval_3 retval_2 )
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  EX (v: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  (store_string orig l )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.undef_full v len )
.

Definition p006_parse_nested_parens_entail_wit_2 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (v_2: Z) (output_l_2: (@list Z)) (retval: Z) ,
  “ (output_l_2 = (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))) ” 
  &&  “ (retval = (Zlength (output_l_2))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= len) ” 
  &&  “ (problem_6_spec l output_l_2 ) ” 
  &&  “ (0 <= ((string_length (l)) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string orig l )
  **  (IntArray.seg v_2 0 retval output_l_2 )
  **  (IntArray.undef_seg v_2 retval len )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval)
|--
  EX (v: Z)  (out_size: Z)  (output_l: (@list Z))  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (output_l = (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))) ” 
  &&  “ (problem_6_spec l output_l ) ” 
  &&  “ ((Zlength (output_l)) = retval) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= (Zlength (output_l))) ” 
  &&  “ ((Zlength (output_l)) <= len) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_l)))
  **  (IntArray.seg v 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg v (Zlength (output_l)) len )
.

Definition p006_parse_nested_parens_return_wit_1 := 
forall (orig: Z) (len: Z) (l: (@list Z)) (output_l_2: (@list Z)) (out: Z) (out_data: Z) (out_size: Z) (out_size_2: Z) (v: Z) ,
  “ (out <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (output_l_2 = (paren_final_output ((paren_prefix_output (len) (l))) ((paren_prefix_in_group (len) (l))) ((paren_prefix_max (len) (l))))) ” 
  &&  “ (problem_6_spec l output_l_2 ) ” 
  &&  “ ((Zlength (output_l_2)) = out_size) ” 
  &&  “ (out_size_2 = (Zlength (output_l_2))) ” 
  &&  “ (0 <= (Zlength (output_l_2))) ” 
  &&  “ ((Zlength (output_l_2)) <= len) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (Zlength (output_l_2)))
  **  (IntArray.seg v 0 (Zlength (output_l_2)) output_l_2 )
  **  (IntArray.undef_seg v (Zlength (output_l_2)) len )
|--
  EX (data: Z)  (output_size: Z)  (output_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((Zlength (output_l)) = output_size) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= len) ” 
  &&  “ (problem_6_spec l output_l ) ”
  &&  (CharArray.full orig (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size len )
.

Definition p006_parse_nested_parens_partial_solve_wit_1 := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) ,
  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p006_parse_nested_parens_partial_solve_wit_2_pure := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_2_aux := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p006_parse_nested_parens_partial_solve_wit_2 := p006_parse_nested_parens_partial_solve_wit_2_pure -> p006_parse_nested_parens_partial_solve_wit_2_aux.

Definition p006_parse_nested_parens_partial_solve_wit_3_pure := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "paren_string" ) )) # Ptr  |-> paren_string_pre)
|--
  “ (retval >= 0) ” 
  &&  “ (retval < INT_MAX) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_3_aux := 
forall (paren_string_pre: Z) (orig: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
|--
  “ (retval >= 0) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (paren_string_pre = orig) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full paren_string_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p006_parse_nested_parens_partial_solve_wit_3 := p006_parse_nested_parens_partial_solve_wit_3_pure -> p006_parse_nested_parens_partial_solve_wit_3_aux.

Definition p006_parse_nested_parens_partial_solve_wit_4_pure := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (v: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "paren_string" ) )) # Ptr  |-> orig)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  (store_string orig l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.undef_full v len )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p006_parse_nested_parens_partial_solve_wit_4_aux := 
forall (orig: Z) (len: Z) (l: (@list Z)) (out: Z) (v: Z) ,
  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string orig l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.undef_full v len )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ((string_length (l)) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_6_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (store_string orig l )
  **  (IntArray.undef_full v len )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
.

Definition p006_parse_nested_parens_partial_solve_wit_4 := p006_parse_nested_parens_partial_solve_wit_4_pure -> p006_parse_nested_parens_partial_solve_wit_4_aux.

Module Type VC_Correct.

Include char_array_Strategy_Correct.
Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_write_output_value_return_wit_1 : write_output_value_return_wit_1.
Axiom proof_of_write_output_value_partial_solve_wit_1 : write_output_value_partial_solve_wit_1.
Axiom proof_of_fill_paren_depths_safety_wit_1 : fill_paren_depths_safety_wit_1.
Axiom proof_of_fill_paren_depths_safety_wit_2 : fill_paren_depths_safety_wit_2.
Axiom proof_of_fill_paren_depths_safety_wit_3 : fill_paren_depths_safety_wit_3.
Axiom proof_of_fill_paren_depths_safety_wit_4 : fill_paren_depths_safety_wit_4.
Axiom proof_of_fill_paren_depths_safety_wit_5 : fill_paren_depths_safety_wit_5.
Axiom proof_of_fill_paren_depths_safety_wit_6 : fill_paren_depths_safety_wit_6.
Axiom proof_of_fill_paren_depths_safety_wit_7 : fill_paren_depths_safety_wit_7.
Axiom proof_of_fill_paren_depths_safety_wit_8 : fill_paren_depths_safety_wit_8.
Axiom proof_of_fill_paren_depths_safety_wit_9 : fill_paren_depths_safety_wit_9.
Axiom proof_of_fill_paren_depths_safety_wit_10 : fill_paren_depths_safety_wit_10.
Axiom proof_of_fill_paren_depths_safety_wit_11 : fill_paren_depths_safety_wit_11.
Axiom proof_of_fill_paren_depths_safety_wit_12 : fill_paren_depths_safety_wit_12.
Axiom proof_of_fill_paren_depths_safety_wit_13 : fill_paren_depths_safety_wit_13.
Axiom proof_of_fill_paren_depths_safety_wit_14 : fill_paren_depths_safety_wit_14.
Axiom proof_of_fill_paren_depths_safety_wit_15 : fill_paren_depths_safety_wit_15.
Axiom proof_of_fill_paren_depths_safety_wit_16 : fill_paren_depths_safety_wit_16.
Axiom proof_of_fill_paren_depths_safety_wit_17 : fill_paren_depths_safety_wit_17.
Axiom proof_of_fill_paren_depths_safety_wit_18 : fill_paren_depths_safety_wit_18.
Axiom proof_of_fill_paren_depths_safety_wit_19 : fill_paren_depths_safety_wit_19.
Axiom proof_of_fill_paren_depths_safety_wit_20 : fill_paren_depths_safety_wit_20.
Axiom proof_of_fill_paren_depths_safety_wit_21 : fill_paren_depths_safety_wit_21.
Axiom proof_of_fill_paren_depths_safety_wit_22 : fill_paren_depths_safety_wit_22.
Axiom proof_of_fill_paren_depths_safety_wit_23 : fill_paren_depths_safety_wit_23.
Axiom proof_of_fill_paren_depths_safety_wit_24 : fill_paren_depths_safety_wit_24.
Axiom proof_of_fill_paren_depths_safety_wit_25 : fill_paren_depths_safety_wit_25.
Axiom proof_of_fill_paren_depths_safety_wit_26 : fill_paren_depths_safety_wit_26.
Axiom proof_of_fill_paren_depths_entail_wit_1 : fill_paren_depths_entail_wit_1.
Axiom proof_of_fill_paren_depths_entail_wit_2 : fill_paren_depths_entail_wit_2.
Axiom proof_of_fill_paren_depths_entail_wit_3 : fill_paren_depths_entail_wit_3.
Axiom proof_of_fill_paren_depths_entail_wit_4 : fill_paren_depths_entail_wit_4.
Axiom proof_of_fill_paren_depths_entail_wit_5_1 : fill_paren_depths_entail_wit_5_1.
Axiom proof_of_fill_paren_depths_entail_wit_5_2 : fill_paren_depths_entail_wit_5_2.
Axiom proof_of_fill_paren_depths_entail_wit_5_3 : fill_paren_depths_entail_wit_5_3.
Axiom proof_of_fill_paren_depths_entail_wit_5_4 : fill_paren_depths_entail_wit_5_4.
Axiom proof_of_fill_paren_depths_entail_wit_5_5 : fill_paren_depths_entail_wit_5_5.
Axiom proof_of_fill_paren_depths_entail_wit_5_6 : fill_paren_depths_entail_wit_5_6.
Axiom proof_of_fill_paren_depths_entail_wit_6 : fill_paren_depths_entail_wit_6.
Axiom proof_of_fill_paren_depths_entail_wit_7 : fill_paren_depths_entail_wit_7.
Axiom proof_of_fill_paren_depths_entail_wit_8_1 : fill_paren_depths_entail_wit_8_1.
Axiom proof_of_fill_paren_depths_entail_wit_8_2 : fill_paren_depths_entail_wit_8_2.
Axiom proof_of_fill_paren_depths_return_wit_1 : fill_paren_depths_return_wit_1.
Axiom proof_of_fill_paren_depths_partial_solve_wit_1 : fill_paren_depths_partial_solve_wit_1.
Axiom proof_of_fill_paren_depths_partial_solve_wit_2 : fill_paren_depths_partial_solve_wit_2.
Axiom proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Axiom proof_of_p006_parse_nested_parens_entail_wit_2 : p006_parse_nested_parens_entail_wit_2.
Axiom proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_1 : p006_parse_nested_parens_partial_solve_wit_1.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_2_pure : p006_parse_nested_parens_partial_solve_wit_2_pure.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_2 : p006_parse_nested_parens_partial_solve_wit_2.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_3_pure : p006_parse_nested_parens_partial_solve_wit_3_pure.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_3 : p006_parse_nested_parens_partial_solve_wit_3.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_4_pure : p006_parse_nested_parens_partial_solve_wit_4_pure.
Axiom proof_of_p006_parse_nested_parens_partial_solve_wit_4 : p006_parse_nested_parens_partial_solve_wit_4.

End VC_Correct.
