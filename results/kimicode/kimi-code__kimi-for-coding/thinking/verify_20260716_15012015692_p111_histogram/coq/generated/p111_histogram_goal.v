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
Require Import SimpleC.StdLib.string_lib.
Require Import p111_histogram.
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
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function histogram -----*)

Definition histogram_safety_wit_1 := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (valid_string input )) (PreH4 : ((string_length (input)) < INT_MAX)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH6 : (problem_111_pre_z input )) ,
  ((( &( "max" ) )) # Int  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_2 := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (valid_string input )) (PreH4 : ((string_length (input)) < INT_MAX)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH6 : (problem_111_pre_z input )) ,
  ((( &( "keys" ) )) # Ptr  |->_)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition histogram_safety_wit_3 := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (valid_string input )) (PreH5 : ((string_length (input)) < INT_MAX)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH7 : (problem_111_pre_z input )) ,
  ((( &( "values" ) )) # Ptr  |->_)
  **  (CharArray.undef_full retval_2 256 )
  **  ((( &( "keys" ) )) # Ptr  |-> retval_2)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition histogram_safety_wit_4 := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  (IntArray.undef_full retval_3 256 )
  **  ((( &( "values" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 256 )
  **  ((( &( "keys" ) )) # Ptr  |-> retval_2)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_5 := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  ((( &( "size" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_3 256 )
  **  ((( &( "values" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 256 )
  **  ((( &( "keys" ) )) # Ptr  |-> retval_2)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_6 := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 256 )
  **  ((( &( "values" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 256 )
  **  ((( &( "keys" ) )) # Ptr  |-> retval_2)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_7 := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 256 )
  **  ((( &( "values" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 256 )
  **  ((( &( "keys" ) )) # Ptr  |-> retval_2)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_8 := 
forall (input: (@list Z)) (test_addr_v: Z) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= 256)) (PreH3 : (ch = 0)) (PreH4 : ((Zlength (count_list)) = i)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list) (0)) = 0))) (PreH6 : (out_addr_v <> 0)) (PreH7 : (ch = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_addr_v)
  **  ((( &( "values" ) )) # Ptr  |-> values_addr_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "test" ) )) # Ptr  |-> test_addr_v)
  **  (store_string test_addr_v input )
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 i count_list )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition histogram_safety_wit_9 := 
forall (input: (@list Z)) (test_addr_v: Z) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list: (@list Z)) (ch: Z) (i: Z) (PreH1 : (i < 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (ch = 0)) (PreH5 : ((Zlength (count_list)) = i)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list) (0)) = 0))) (PreH7 : (out_addr_v <> 0)) (PreH8 : (ch = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_addr_v)
  **  ((( &( "values" ) )) # Ptr  |-> values_addr_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "test" ) )) # Ptr  |-> test_addr_v)
  **  (store_string test_addr_v input )
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 i count_list )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_10 := 
forall (input: (@list Z)) (test_addr_v: Z) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (ch = 0)) (PreH6 : ((Zlength (count_list)) = i)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list) (0)) = 0))) (PreH8 : (out_addr_v <> 0)) (PreH9 : (ch = 0)) ,
  (IntArray.seg ( &( "count" ) ) 0 (i + 1 ) (app (count_list) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full test_addr_v ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_seg ( &( "count" ) ) (i + 1 ) 256 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_addr_v)
  **  ((( &( "values" ) )) # Ptr  |-> values_addr_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "test" ) )) # Ptr  |-> test_addr_v)
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_11 := 
forall (input: (@list Z)) (test_addr_v: Z) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list: (@list Z)) (ch: Z) (i: Z) (PreH1 : (i >= 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (ch = 0)) (PreH5 : ((Zlength (count_list)) = i)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list) (0)) = 0))) (PreH7 : (out_addr_v <> 0)) (PreH8 : (ch = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> 0)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((( &( "keys" ) )) # Ptr  |-> keys_addr_v)
  **  ((( &( "values" ) )) # Ptr  |-> values_addr_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
  **  ((( &( "test" ) )) # Ptr  |-> test_addr_v)
  **  (store_string test_addr_v input )
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 i count_list )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_12 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= (string_length (input)))) (PreH3 : (i < INT_MAX)) (PreH4 : (0 <= max_count)) (PreH5 : (max_count <= i)) (PreH6 : (problem_111_scan_state_z input i count_list max_count )) (PreH7 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH8 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH9 : (out <> 0)) (PreH10 : (ch = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_13 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= (string_length (input)))) (PreH4 : (i < INT_MAX)) (PreH5 : (0 <= max_count)) (PreH6 : (max_count <= i)) (PreH7 : (problem_111_scan_state_z input i count_list max_count )) (PreH8 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH9 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH10 : (out <> 0)) (PreH11 : (ch = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition histogram_safety_wit_14 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) <> 32)) (PreH2 : ((Znth i (c_string (input)) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (0 <= max_count)) (PreH7 : (max_count <= i)) (PreH8 : (problem_111_scan_state_z input i count_list max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) (PreH12 : (ch = 0)) ,
  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_15 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= (Znth i (c_string (input)) 0))) (PreH2 : ((Znth i (c_string (input)) 0) <> 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition histogram_safety_wit_16 := 
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) ”
) \/
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) ”
).

Definition histogram_safety_wit_16_split_goal_1 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 ) <= INT_MAX) ”
.

Definition histogram_safety_wit_16_split_goal_2 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ ((INT_MIN) <= ((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) ”
.

Definition histogram_safety_wit_17 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition histogram_safety_wit_18 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) 0))
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_19 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_20 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 > (Znth i (c_string (input)) 0))) (PreH2 : ((Znth i (c_string (input)) 0) <> 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_21 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) >= 256)) (PreH2 : (0 <= (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_22 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) = 32)) (PreH2 : ((Znth i (c_string (input)) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (0 <= max_count)) (PreH7 : (max_count <= i)) (PreH8 : (problem_111_scan_state_z input i count_list max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) (PreH12 : (ch = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.undef_full keys 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.undef_full values 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_23 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH2 : (0 <= ch)) (PreH3 : (ch <= 256)) (PreH4 : (0 <= size_count)) (PreH5 : (size_count <= ch)) (PreH6 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH7 : ((Zlength (keys_prefix)) = size_count)) (PreH8 : (out <> 0)) ,
  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> size_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition histogram_safety_wit_24 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : ((Znth ch count_list 0) = max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (ch < 256)) (PreH4 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH5 : (0 <= ch)) (PreH6 : (ch <= 256)) (PreH7 : (0 <= size_count)) (PreH8 : (size_count <= ch)) (PreH9 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH10 : ((Zlength (keys_prefix)) = size_count)) (PreH11 : (out <> 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> size_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_25 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH11 : ((Zlength (keys_prefix)) = size_count)) (PreH12 : (out <> 0)) ,
  (IntArray.seg values 0 (size_count + 1 ) (app (values_prefix) ((cons ((Znth ch count_list 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg values (size_count + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 (size_count + 1 ) (app (keys_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> size_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ ((size_count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (size_count + 1 )) ”
.

Definition histogram_safety_wit_26 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH11 : ((Zlength (keys_prefix)) = size_count)) (PreH12 : (out <> 0)) ,
  (IntArray.seg values 0 (size_count + 1 ) (app (values_prefix) ((cons ((Znth ch count_list 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg values (size_count + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 (size_count + 1 ) (app (keys_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> size_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition histogram_safety_wit_27 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH11 : ((Zlength (keys_prefix)) = size_count)) (PreH12 : (out <> 0)) ,
  (IntArray.seg values 0 (size_count + 1 ) (app (values_prefix) ((cons ((Znth ch count_list 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg values (size_count + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 (size_count + 1 ) (app (keys_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> (size_count + 1 ))
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ ((ch + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (ch + 1 )) ”
.

Definition histogram_safety_wit_28 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : ((Znth ch count_list 0) <> max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (ch < 256)) (PreH4 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH5 : (0 <= ch)) (PreH6 : (ch <= 256)) (PreH7 : (0 <= size_count)) (PreH8 : (size_count <= ch)) (PreH9 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH10 : ((Zlength (keys_prefix)) = size_count)) (PreH11 : (out <> 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> size_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ ((ch + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (ch + 1 )) ”
.

Definition histogram_safety_wit_29 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (max_count <= 0)) (PreH2 : ((Znth ch count_list 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH11 : ((Zlength (keys_prefix)) = size_count)) (PreH12 : (out <> 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "max" ) )) # Int  |-> max_count)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "size" ) )) # Int  |-> size_count)
  **  ((( &( "test" ) )) # Ptr  |-> test)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ ((ch + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (ch + 1 )) ”
.

Definition histogram_entail_wit_1 := 
(
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
|--
  EX (count_list: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Zlength (count_list)) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (count_list) (0)) = 0)) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 = 0) ”
  &&  (store_string test_pre input )
  **  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 0 count_list )
  **  (IntArray.undef_seg ( &( "count" ) ) 0 256 )
) \/
(
forall (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
).

Definition histogram_entail_wit_1_split_goal_1 := 
forall (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition histogram_entail_wit_1_split_goal_spatial := 
forall (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
|--
  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
.

Definition histogram_entail_wit_2 := 
(
forall (input: (@list Z)) (test_addr_v: Z) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (ch = 0)) (PreH6 : ((Zlength (count_list_2)) = i)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH8 : (out_addr_v <> 0)) (PreH9 : (ch = 0)) ,
  (IntArray.seg ( &( "count" ) ) 0 (i + 1 ) (app (count_list_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full test_addr_v ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_seg ( &( "count" ) ) (i + 1 ) 256 )
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (count_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ (ch = 0) ” 
  &&  “ ((Zlength (count_list)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (count_list) (0)) = 0)) ” 
  &&  “ (out_addr_v <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (store_string test_addr_v input )
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 (i + 1 ) count_list )
  **  (IntArray.undef_seg ( &( "count" ) ) (i + 1 ) 256 )
) \/
(
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (ch = 0)) (PreH6 : ((Zlength (count_list_2)) = i)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH8 : (out_addr_v <> 0)) (PreH9 : (ch = 0)) ,
  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  “ (((Znth (0) ((app (count_list_2) ((cons (0) ((@nil Z)))))) (0)) = 0) /\ ((Znth (((i + 1 ) - 1 )) ((app (count_list_2) ((cons (0) ((@nil Z)))))) (0)) = 0)) ” 
  &&  “ ((Zlength ((app (count_list_2) ((cons (0) ((@nil Z))))))) = (i + 1 )) ”
  &&  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
).

Definition histogram_entail_wit_2_split_goal_1 := 
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (ch = 0)) (PreH6 : ((Zlength (count_list_2)) = i)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH8 : (out_addr_v <> 0)) (PreH9 : (ch = 0)) ,
  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  “ (((Znth (0) ((app (count_list_2) ((cons (0) ((@nil Z)))))) (0)) = 0) /\ ((Znth (((i + 1 ) - 1 )) ((app (count_list_2) ((cons (0) ((@nil Z)))))) (0)) = 0)) ”
.

Definition histogram_entail_wit_2_split_goal_2 := 
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (ch = 0)) (PreH6 : ((Zlength (count_list_2)) = i)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH8 : (out_addr_v <> 0)) (PreH9 : (ch = 0)) ,
  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  “ ((Zlength ((app (count_list_2) ((cons (0) ((@nil Z))))))) = (i + 1 )) ”
.

Definition histogram_entail_wit_2_split_goal_spatial := 
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (ch = 0)) (PreH6 : ((Zlength (count_list_2)) = i)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH8 : (out_addr_v <> 0)) (PreH9 : (ch = 0)) ,
  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
.

Definition histogram_entail_wit_3 := 
(
forall (input: (@list Z)) (test_addr_v: Z) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (i >= 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (ch = 0)) (PreH5 : ((Zlength (count_list_2)) = i)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH7 : (out_addr_v <> 0)) (PreH8 : (ch = 0)) ,
  ((( &( "size" ) )) # Int  |-> 0)
  **  (store_string test_addr_v input )
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 i count_list_2 )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
|--
  EX (count_list: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (string_length (input))) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (problem_111_scan_state_z input 0 count_list 0 ) ” 
  &&  “ (0 <= (Znth (0) ((c_string (input))) (0))) ” 
  &&  “ ((Znth (0) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out_addr_v <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (store_string test_addr_v input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  (IntArray.undef_full values_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
) \/
(
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i >= 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (ch = 0)) (PreH8 : ((Zlength (count_list_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH10 : (out_addr_v <> 0)) (PreH11 : (ch = 0)) ,
  ((( &( "size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  “ ((Znth (0) ((c_string (input))) (0)) < 256) ” 
  &&  “ (0 <= (Znth (0) ((c_string (input))) (0))) ” 
  &&  “ (problem_111_scan_state_z input 0 count_list_2 0 ) ” 
  &&  “ (0 <= (string_length (input))) ”
  &&  (CharArray.undef_full keys_addr_v 256 )
  **  (IntArray.undef_full values_addr_v 256 )
).

Definition histogram_entail_wit_3_split_goal_1 := 
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i >= 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (ch = 0)) (PreH8 : ((Zlength (count_list_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH10 : (out_addr_v <> 0)) (PreH11 : (ch = 0)) ,
  ((( &( "size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  “ ((Znth (0) ((c_string (input))) (0)) < 256) ”
.

Definition histogram_entail_wit_3_split_goal_2 := 
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i >= 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (ch = 0)) (PreH8 : ((Zlength (count_list_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH10 : (out_addr_v <> 0)) (PreH11 : (ch = 0)) ,
  ((( &( "size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  “ (0 <= (Znth (0) ((c_string (input))) (0))) ”
.

Definition histogram_entail_wit_3_split_goal_3 := 
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i >= 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (ch = 0)) (PreH8 : ((Zlength (count_list_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH10 : (out_addr_v <> 0)) (PreH11 : (ch = 0)) ,
  ((( &( "size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  “ (problem_111_scan_state_z input 0 count_list_2 0 ) ”
.

Definition histogram_entail_wit_3_split_goal_4 := 
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i >= 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (ch = 0)) (PreH8 : ((Zlength (count_list_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH10 : (out_addr_v <> 0)) (PreH11 : (ch = 0)) ,
  ((( &( "size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  “ (0 <= (string_length (input))) ”
.

Definition histogram_entail_wit_3_split_goal_spatial := 
forall (input: (@list Z)) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list_2: (@list Z)) (ch: Z) (i: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i >= 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (ch = 0)) (PreH8 : ((Zlength (count_list_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list_2) (0)) = 0))) (PreH10 : (out_addr_v <> 0)) (PreH11 : (ch = 0)) ,
  ((( &( "size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
|--
  (CharArray.undef_full keys_addr_v 256 )
  **  (IntArray.undef_full values_addr_v 256 )
.

Definition histogram_entail_wit_4_1 := 
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (count_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0)) ” 
  &&  “ ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= (i + 1 )) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) count_list (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) ) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
) \/
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) ) ” 
  &&  “ ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= (i + 1 )) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_1_split_goal_1 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ”
.

Definition histogram_entail_wit_4_1_split_goal_2 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ”
.

Definition histogram_entail_wit_4_1_split_goal_3 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) ) ”
.

Definition histogram_entail_wit_4_1_split_goal_4 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= (i + 1 )) ”
.

Definition histogram_entail_wit_4_1_split_goal_5 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) < INT_MAX) ”
.

Definition histogram_entail_wit_4_1_split_goal_6 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_1_split_goal_spatial := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_2 := 
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (count_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (max_count <= (i + 1 )) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) count_list max_count ) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
) \/
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) max_count ) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_2_split_goal_1 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ”
.

Definition histogram_entail_wit_4_2_split_goal_2 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ”
.

Definition histogram_entail_wit_4_2_split_goal_3 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) max_count ) ”
.

Definition histogram_entail_wit_4_2_split_goal_4 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) < INT_MAX) ”
.

Definition histogram_entail_wit_4_2_split_goal_5 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_2_split_goal_spatial := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list_2 0) + 1 )) (count_list_2)) 0) <= max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_3 := 
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 > (Znth i (c_string (input)) 0))) (PreH2 : ((Znth i (c_string (input)) 0) <> 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (count_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (max_count <= (i + 1 )) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) count_list max_count ) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
) \/
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) count_list_2 max_count ) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_3_split_goal_1 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ”
.

Definition histogram_entail_wit_4_3_split_goal_2 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ”
.

Definition histogram_entail_wit_4_3_split_goal_3 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) count_list_2 max_count ) ”
.

Definition histogram_entail_wit_4_3_split_goal_4 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) < INT_MAX) ”
.

Definition histogram_entail_wit_4_3_split_goal_5 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_3_split_goal_spatial := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_4 := 
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) >= 256)) (PreH2 : (0 <= (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (count_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (max_count <= (i + 1 )) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) count_list max_count ) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
) \/
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) count_list_2 max_count ) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_4_split_goal_1 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ”
.

Definition histogram_entail_wit_4_4_split_goal_2 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ”
.

Definition histogram_entail_wit_4_4_split_goal_3 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) count_list_2 max_count ) ”
.

Definition histogram_entail_wit_4_4_split_goal_4 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) < INT_MAX) ”
.

Definition histogram_entail_wit_4_4_split_goal_5 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_4_split_goal_spatial := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_5 := 
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) = 32)) (PreH2 : ((Znth i (c_string (input)) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (0 <= max_count)) (PreH7 : (max_count <= i)) (PreH8 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) (PreH12 : (ch = 0)) ,
  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (count_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (max_count <= (i + 1 )) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) count_list max_count ) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
) \/
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ” 
  &&  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) count_list_2 max_count ) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_5_split_goal_1 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth ((i + 1 )) ((c_string (input))) (0)) < 256) ”
.

Definition histogram_entail_wit_4_5_split_goal_2 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= (Znth ((i + 1 )) ((c_string (input))) (0))) ”
.

Definition histogram_entail_wit_4_5_split_goal_3 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) count_list_2 max_count ) ”
.

Definition histogram_entail_wit_4_5_split_goal_4 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) < INT_MAX) ”
.

Definition histogram_entail_wit_4_5_split_goal_5 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_5_split_goal_spatial := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (i < INT_MAX)) (PreH7 : (0 <= max_count)) (PreH8 : (max_count <= i)) (PreH9 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH10 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH11 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH12 : (out <> 0)) (PreH13 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_5 := 
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= (string_length (input)))) (PreH4 : (i < INT_MAX)) (PreH5 : (0 <= max_count)) (PreH6 : (max_count <= i)) (PreH7 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH8 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH9 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH10 : (out <> 0)) (PreH11 : (ch = 0)) ,
  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (count_list: (@list Z)) ,
  “ (i = (string_length (input))) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (ch = 0) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (problem_111_scan_state_z input i count_list max_count ) ” 
  &&  “ (0 <= (Znth (i) ((c_string (input))) (0))) ” 
  &&  “ ((Znth (i) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
) \/
(
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (0 <= max_count)) (PreH7 : (max_count <= i)) (PreH8 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) (PreH12 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (i = (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_5_split_goal_1 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (0 <= max_count)) (PreH7 : (max_count <= i)) (PreH8 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) (PreH12 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (i = (string_length (input))) ”
.

Definition histogram_entail_wit_5_split_goal_spatial := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (0 <= max_count)) (PreH7 : (max_count <= i)) (PreH8 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) (PreH12 : (ch = 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_6 := 
(
forall (input: (@list Z)) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (ch: Z) (test: Z) (keys: Z) (values: Z) (out: Z) (PreH1 : (i = (string_length (input)))) (PreH2 : (i < INT_MAX)) (PreH3 : (ch = 0)) (PreH4 : (0 <= max_count)) (PreH5 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH6 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH7 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH8 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (keys_prefix: (@list Z))  (values_prefix: (@list Z))  (size_count: Z)  (count_list: (@list Z)) ,
  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 256) ” 
  &&  “ (0 <= size_count) ” 
  &&  “ (size_count <= ch) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix ) ” 
  &&  “ ((Zlength (keys_prefix)) = size_count) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "size" ) )) # Int  |-> size_count)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
) \/
(
forall (input: (@list Z)) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (ch: Z) (keys: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i = (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (ch = 0)) (PreH7 : (0 <= max_count)) (PreH8 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full keys 256 )
|--
  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (problem_111_output_prefix_z count_list_2 max_count ch (@nil Z) (@nil Z) ) ”
  &&  (CharArray.undef_full keys 256 )
  **  ((( &( "size" ) )) # Int  |-> 0)
).

Definition histogram_entail_wit_6_split_goal_1 := 
forall (input: (@list Z)) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (ch: Z) (keys: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i = (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (ch = 0)) (PreH7 : (0 <= max_count)) (PreH8 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full keys 256 )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition histogram_entail_wit_6_split_goal_2 := 
forall (input: (@list Z)) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (ch: Z) (keys: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i = (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (ch = 0)) (PreH7 : (0 <= max_count)) (PreH8 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full keys 256 )
|--
  “ (problem_111_output_prefix_z count_list_2 max_count ch (@nil Z) (@nil Z) ) ”
.

Definition histogram_entail_wit_6_split_goal_spatial := 
forall (input: (@list Z)) (count_list_2: (@list Z)) (max_count: Z) (i: Z) (ch: Z) (keys: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i = (string_length (input)))) (PreH5 : (i < INT_MAX)) (PreH6 : (ch = 0)) (PreH7 : (0 <= max_count)) (PreH8 : (problem_111_scan_state_z input i count_list_2 max_count )) (PreH9 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH10 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH11 : (out <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full keys 256 )
|--
  (CharArray.undef_full keys 256 )
  **  ((( &( "size" ) )) # Int  |-> 0)
.

Definition histogram_entail_wit_7_1 := 
(
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (IntArray.seg values 0 (size_count + 1 ) (app (values_prefix_2) ((cons ((Znth ch count_list_2 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg values (size_count + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.seg keys 0 (size_count + 1 ) (app (keys_prefix_2) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  EX (keys_prefix: (@list Z))  (values_prefix: (@list Z))  (count_list: (@list Z)) ,
  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (0 <= (ch + 1 )) ” 
  &&  “ ((ch + 1 ) <= 256) ” 
  &&  “ (0 <= (size_count + 1 )) ” 
  &&  “ ((size_count + 1 ) <= (ch + 1 )) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count (ch + 1 ) keys_prefix values_prefix ) ” 
  &&  “ ((Zlength (keys_prefix)) = (size_count + 1 )) ” 
  &&  “ (out <> 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 (size_count + 1 ) keys_prefix )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (IntArray.seg values 0 (size_count + 1 ) values_prefix )
  **  (IntArray.undef_seg values (size_count + 1 ) 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (size_count + 1 ))
) \/
(
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  TT && emp 
|--
  “ (size_count = (size_count + 1 )) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count ) ” 
  &&  “ (0 <= (ch + 1 )) ” 
  &&  “ ((ch + 1 ) <= 256) ” 
  &&  “ (0 <= (size_count + 1 )) ” 
  &&  “ ((size_count + 1 ) <= (ch + 1 )) ” 
  &&  “ (problem_111_output_prefix_z count_list_2 max_count (ch + 1 ) (app (keys_prefix_2) ((cons (ch) ((@nil Z))))) (app (values_prefix_2) ((cons ((Znth ch count_list_2 0)) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((app (keys_prefix_2) ((cons (ch) ((@nil Z))))))) = (size_count + 1 )) ” 
  &&  “ (out <> 0) ”
  &&  emp
).

Definition histogram_entail_wit_7_1_split_goal_1 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (size_count = (size_count + 1 ))
.

Definition histogram_entail_wit_7_1_split_goal_2 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )
.

Definition histogram_entail_wit_7_1_split_goal_3 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (0 <= (ch + 1 ))
.

Definition histogram_entail_wit_7_1_split_goal_4 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  ((ch + 1 ) <= 256)
.

Definition histogram_entail_wit_7_1_split_goal_5 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (0 <= (size_count + 1 ))
.

Definition histogram_entail_wit_7_1_split_goal_6 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  ((size_count + 1 ) <= (ch + 1 ))
.

Definition histogram_entail_wit_7_1_split_goal_7 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (problem_111_output_prefix_z count_list_2 max_count (ch + 1 ) (app (keys_prefix_2) ((cons (ch) ((@nil Z))))) (app (values_prefix_2) ((cons ((Znth ch count_list_2 0)) ((@nil Z))))) )
.

Definition histogram_entail_wit_7_1_split_goal_8 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  ((Zlength ((app (keys_prefix_2) ((cons (ch) ((@nil Z))))))) = (size_count + 1 ))
.

Definition histogram_entail_wit_7_1_split_goal_9 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (out <> 0)
.

Definition histogram_entail_wit_7_2 := 
(
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : ((Znth ch count_list_2 0) <> max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (ch < 256)) (PreH4 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH5 : (0 <= ch)) (PreH6 : (ch <= 256)) (PreH7 : (0 <= size_count)) (PreH8 : (size_count <= ch)) (PreH9 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH10 : ((Zlength (keys_prefix_2)) = size_count)) (PreH11 : (out <> 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.seg keys 0 size_count keys_prefix_2 )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix_2 )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  EX (keys_prefix: (@list Z))  (values_prefix: (@list Z))  (count_list: (@list Z)) ,
  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (0 <= (ch + 1 )) ” 
  &&  “ ((ch + 1 ) <= 256) ” 
  &&  “ (0 <= size_count) ” 
  &&  “ (size_count <= (ch + 1 )) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count (ch + 1 ) keys_prefix values_prefix ) ” 
  &&  “ ((Zlength (keys_prefix)) = size_count) ” 
  &&  “ (out <> 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
) \/
(
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : ((Znth ch count_list_2 0) <> max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (ch < 256)) (PreH4 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH5 : (0 <= ch)) (PreH6 : (ch <= 256)) (PreH7 : (0 <= size_count)) (PreH8 : (size_count <= ch)) (PreH9 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH10 : ((Zlength (keys_prefix_2)) = size_count)) (PreH11 : (out <> 0)) ,
  TT && emp 
|--
  “ (problem_111_output_prefix_z count_list_2 max_count (ch + 1 ) keys_prefix_2 values_prefix_2 ) ”
  &&  emp
).

Definition histogram_entail_wit_7_2_split_goal_1 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : ((Znth ch count_list_2 0) <> max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (ch < 256)) (PreH4 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH5 : (0 <= ch)) (PreH6 : (ch <= 256)) (PreH7 : (0 <= size_count)) (PreH8 : (size_count <= ch)) (PreH9 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH10 : ((Zlength (keys_prefix_2)) = size_count)) (PreH11 : (out <> 0)) ,
  (problem_111_output_prefix_z count_list_2 max_count (ch + 1 ) keys_prefix_2 values_prefix_2 )
.

Definition histogram_entail_wit_7_3 := 
(
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count <= 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.seg keys 0 size_count keys_prefix_2 )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix_2 )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  EX (keys_prefix: (@list Z))  (values_prefix: (@list Z))  (count_list: (@list Z)) ,
  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (0 <= (ch + 1 )) ” 
  &&  “ ((ch + 1 ) <= 256) ” 
  &&  “ (0 <= size_count) ” 
  &&  “ (size_count <= (ch + 1 )) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count (ch + 1 ) keys_prefix values_prefix ) ” 
  &&  “ ((Zlength (keys_prefix)) = size_count) ” 
  &&  “ (out <> 0) ”
  &&  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
) \/
(
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count <= 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  TT && emp 
|--
  “ (problem_111_output_prefix_z count_list_2 max_count (ch + 1 ) keys_prefix_2 values_prefix_2 ) ”
  &&  emp
).

Definition histogram_entail_wit_7_3_split_goal_1 := 
forall (input: (@list Z)) (out: Z) (keys_prefix_2: (@list Z)) (values_prefix_2: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (max_count <= 0)) (PreH2 : ((Znth ch count_list_2 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix_2 values_prefix_2 )) (PreH11 : ((Zlength (keys_prefix_2)) = size_count)) (PreH12 : (out <> 0)) ,
  (problem_111_output_prefix_z count_list_2 max_count (ch + 1 ) keys_prefix_2 values_prefix_2 )
.

Definition histogram_entail_wit_8 := 
(
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (ch >= 256)) (PreH2 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH3 : (0 <= ch)) (PreH4 : (ch <= 256)) (PreH5 : (0 <= size_count)) (PreH6 : (size_count <= ch)) (PreH7 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix values_prefix )) (PreH8 : ((Zlength (keys_prefix)) = size_count)) (PreH9 : (out <> 0)) ,
  ((( &( "ch" ) )) # Int  |-> ch)
  **  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  EX (keys_list: (@list Z))  (values_list: (@list Z))  (count_list: (@list Z)) ,
  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count 256 keys_list values_list ) ” 
  &&  “ (size_count = (Zlength (keys_list))) ” 
  &&  “ (problem_111_spec_z input keys_list values_list ) ” 
  &&  “ (out <> 0) ”
  &&  (store_string test input )
  **  (CharArray.seg keys 0 size_count keys_list )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_list )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "size" ) )) # Int  |->_)
  **  ((( &( "max" ) )) # Int  |->_)
) \/
(
forall (input: (@list Z)) (out: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list_2: (@list Z)) (max_count: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (ch >= 256)) (PreH3 : (problem_111_scan_state_z input (string_length (input)) count_list_2 max_count )) (PreH4 : (0 <= ch)) (PreH5 : (ch <= 256)) (PreH6 : (0 <= size_count)) (PreH7 : (size_count <= ch)) (PreH8 : (problem_111_output_prefix_z count_list_2 max_count ch keys_prefix values_prefix )) (PreH9 : ((Zlength (keys_prefix)) = size_count)) (PreH10 : (out <> 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list_2 )
|--
  EX (x_3: Z)  (x_2: Z)  (x: Z)  (count_list: (@list Z)) ,
  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count 256 keys_prefix values_prefix ) ” 
  &&  “ (size_count = (Zlength (keys_prefix))) ” 
  &&  “ (problem_111_spec_z input keys_prefix values_prefix ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "max" ) )) # Int  |-> x_3)
  **  ((( &( "size" ) )) # Int  |-> x_2)
  **  ((( &( "i" ) )) # Int  |-> x)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
).

Definition histogram_return_wit_1 := 
forall (test_pre: Z) (input: (@list Z)) (count_list: (@list Z)) (max_count: Z) (keys_list: (@list Z)) (values_list: (@list Z)) (size_2: Z) (test: Z) (keys_2: Z) (values_2: Z) (out: Z) (PreH1 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH2 : (problem_111_output_prefix_z count_list max_count 256 keys_list values_list )) (PreH3 : (size_2 = (Zlength (keys_list)))) (PreH4 : (problem_111_spec_z input keys_list values_list )) (PreH5 : (out <> 0)) ,
  (store_string test input )
  **  (CharArray.seg keys_2 0 size_2 keys_list )
  **  (CharArray.undef_seg keys_2 size_2 256 )
  **  (IntArray.seg values_2 0 size_2 values_list )
  **  (IntArray.undef_seg values_2 size_2 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_2)
  **  ((( &( "size" ) )) # Int  |->_)
  **  ((( &( "max" ) )) # Int  |->_)
|--
  (EX (size: Z)  (values: Z)  (keys: Z) ,
  “ (out <> 0) ” 
  &&  “ (keys = 0) ” 
  &&  “ (size = 0) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size))
  ||
  (EX (size: Z)  (values: Z)  (keys: Z) ,
  “ (out <> 0) ” 
  &&  “ (values = 0) ” 
  &&  “ (size = 0) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size))
  ||
  (EX (value_list: (@list Z))  (key_list: (@list Z))  (size: Z)  (values: Z)  (keys: Z) ,
  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= 256) ” 
  &&  “ ((Zlength (key_list)) = size) ” 
  &&  “ ((Zlength (value_list)) = size) ” 
  &&  “ (problem_111_spec_z input key_list value_list ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 ))
.

Definition histogram_partial_solve_wit_1 := 
forall (test_pre: Z) (input: (@list Z)) (PreH1 : (valid_string input )) (PreH2 : ((string_length (input)) < INT_MAX)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH4 : (problem_111_pre_z input )) ,
  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  (store_string test_pre input )
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ”
  &&  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
.

Definition histogram_partial_solve_wit_2_pure := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (valid_string input )) (PreH4 : ((string_length (input)) < INT_MAX)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH6 : (problem_111_pre_z input )) ,
  ((( &( "keys" ) )) # Ptr  |->_)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (0 <= 256) ” 
  &&  “ (256 < INT_MAX) ”
.

Definition histogram_partial_solve_wit_2_aux := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (valid_string input )) (PreH4 : ((string_length (input)) < INT_MAX)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH6 : (problem_111_pre_z input )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
|--
  “ (0 <= 256) ” 
  &&  “ (256 < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
.

Definition histogram_partial_solve_wit_2 := histogram_partial_solve_wit_2_pure -> histogram_partial_solve_wit_2_aux.

Definition histogram_partial_solve_wit_3_pure := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (valid_string input )) (PreH5 : ((string_length (input)) < INT_MAX)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH7 : (problem_111_pre_z input )) ,
  ((( &( "values" ) )) # Ptr  |->_)
  **  (CharArray.undef_full retval_2 256 )
  **  ((( &( "keys" ) )) # Ptr  |-> retval_2)
  **  ((( &( "max" ) )) # Int  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
|--
  “ (0 <= 256) ” 
  &&  “ (256 < INT_MAX) ”
.

Definition histogram_partial_solve_wit_3_aux := 
forall (test_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (valid_string input )) (PreH5 : ((string_length (input)) < INT_MAX)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH7 : (problem_111_pre_z input )) ,
  (CharArray.undef_full retval_2 256 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
|--
  “ (0 <= 256) ” 
  &&  “ (256 < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ”
  &&  (CharArray.undef_full retval_2 256 )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_full ( &( "count" ) ) 256 )
.

Definition histogram_partial_solve_wit_3 := histogram_partial_solve_wit_3_pure -> histogram_partial_solve_wit_3_aux.

Definition histogram_partial_solve_wit_4 := 
forall (input: (@list Z)) (test_addr_v: Z) (out_addr_v: Z) (values_addr_v: Z) (keys_addr_v: Z) (count_list: (@list Z)) (ch: Z) (i: Z) (PreH1 : (i < 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (ch = 0)) (PreH5 : ((Zlength (count_list)) = i)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list) (0)) = 0))) (PreH7 : (out_addr_v <> 0)) (PreH8 : (ch = 0)) ,
  (store_string test_addr_v input )
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 i count_list )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ (ch = 0) ” 
  &&  “ ((Zlength (count_list)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (count_list) (0)) = 0)) ” 
  &&  “ (out_addr_v <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (((( &( "count" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (CharArray.full test_addr_v ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_seg ( &( "count" ) ) (i + 1 ) 256 )
  **  (IntArray.undef_full values_addr_v 256 )
  **  (CharArray.undef_full keys_addr_v 256 )
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_addr_v)
  **  ((&((out_addr_v)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 i count_list )
.

Definition histogram_partial_solve_wit_5 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) < 256)) (PreH2 : (0 <= (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (i < INT_MAX)) (PreH8 : (0 <= max_count)) (PreH9 : (max_count <= i)) (PreH10 : (problem_111_scan_state_z input i count_list max_count )) (PreH11 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH12 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH13 : (out <> 0)) (PreH14 : (ch = 0)) ,
  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ ((Znth i (c_string (input)) 0) < 256) ” 
  &&  “ (0 <= (Znth i (c_string (input)) 0)) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 32) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (string_length (input))) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (max_count <= i) ” 
  &&  “ (problem_111_scan_state_z input i count_list max_count ) ” 
  &&  “ (0 <= (Znth (i) ((c_string (input))) (0))) ” 
  &&  “ ((Znth (i) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (((( &( "count" ) ) + ((Znth i (c_string (input)) 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i (c_string (input)) 0) count_list 0))
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i (c_string (input)) 0) 0 256 count_list )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition histogram_partial_solve_wit_6 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ ((Znth i (c_string (input)) 0) < 256) ” 
  &&  “ (0 <= (Znth i (c_string (input)) 0)) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 32) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (string_length (input))) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (max_count <= i) ” 
  &&  “ (problem_111_scan_state_z input i count_list max_count ) ” 
  &&  “ (0 <= (Znth (i) ((c_string (input))) (0))) ” 
  &&  “ ((Znth (i) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (((( &( "count" ) ) + ((Znth i (c_string (input)) 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i (c_string (input)) 0) 0 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition histogram_partial_solve_wit_7 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (i < INT_MAX)) (PreH9 : (0 <= max_count)) (PreH10 : (max_count <= i)) (PreH11 : (problem_111_scan_state_z input i count_list max_count )) (PreH12 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH13 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH14 : (out <> 0)) (PreH15 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ ((Znth i (c_string (input)) 0) < 256) ” 
  &&  “ (0 <= (Znth i (c_string (input)) 0)) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 32) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (string_length (input))) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (max_count <= i) ” 
  &&  “ (problem_111_scan_state_z input i count_list max_count ) ” 
  &&  “ (0 <= (Znth (i) ((c_string (input))) (0))) ” 
  &&  “ ((Znth (i) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (((( &( "count" ) ) + ((Znth i (c_string (input)) 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) 0))
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i (c_string (input)) 0) 0 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition histogram_partial_solve_wit_8 := 
forall (input: (@list Z)) (ch: Z) (out: Z) (values: Z) (keys: Z) (test: Z) (count_list: (@list Z)) (max_count: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) 0) > max_count)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (i < INT_MAX)) (PreH10 : (0 <= max_count)) (PreH11 : (max_count <= i)) (PreH12 : (problem_111_scan_state_z input i count_list max_count )) (PreH13 : (0 <= (Znth (i) ((c_string (input))) (0)))) (PreH14 : ((Znth (i) ((c_string (input))) (0)) < 256)) (PreH15 : (out <> 0)) (PreH16 : (ch = 0)) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) 0) > max_count) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ ((Znth i (c_string (input)) 0) < 256) ” 
  &&  “ (0 <= (Znth i (c_string (input)) 0)) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 32) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (string_length (input))) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (0 <= max_count) ” 
  &&  “ (max_count <= i) ” 
  &&  “ (problem_111_scan_state_z input i count_list max_count ) ” 
  &&  “ (0 <= (Znth (i) ((c_string (input))) (0))) ” 
  &&  “ ((Znth (i) ((c_string (input))) (0)) < 256) ” 
  &&  “ (out <> 0) ” 
  &&  “ (ch = 0) ”
  &&  (((( &( "count" ) ) + ((Znth i (c_string (input)) 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) 0))
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i (c_string (input)) 0) 0 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) count_list 0) + 1 )) (count_list)) )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition histogram_partial_solve_wit_9 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (ch < 256)) (PreH2 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH3 : (0 <= ch)) (PreH4 : (ch <= 256)) (PreH5 : (0 <= size_count)) (PreH6 : (size_count <= ch)) (PreH7 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH8 : ((Zlength (keys_prefix)) = size_count)) (PreH9 : (out <> 0)) ,
  (store_string test input )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (ch < 256) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 256) ” 
  &&  “ (0 <= size_count) ” 
  &&  “ (size_count <= ch) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix ) ” 
  &&  “ ((Zlength (keys_prefix)) = size_count) ” 
  &&  “ (out <> 0) ”
  &&  (((( &( "count" ) ) + (ch * sizeof(INT)))) # Int  |-> (Znth ch count_list 0))
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.missing_i ( &( "count" ) ) ch 0 256 count_list )
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
.

Definition histogram_partial_solve_wit_10 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH11 : ((Zlength (keys_prefix)) = size_count)) (PreH12 : (out <> 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (CharArray.undef_seg keys size_count 256 )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ (max_count > 0) ” 
  &&  “ ((Znth ch count_list 0) = max_count) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (ch < 256) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 256) ” 
  &&  “ (0 <= size_count) ” 
  &&  “ (size_count <= ch) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix ) ” 
  &&  “ ((Zlength (keys_prefix)) = size_count) ” 
  &&  “ (out <> 0) ”
  &&  (((keys + (size_count * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i keys size_count size_count 256 )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (CharArray.seg keys 0 size_count keys_prefix )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
.

Definition histogram_partial_solve_wit_11 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH11 : ((Zlength (keys_prefix)) = size_count)) (PreH12 : (out <> 0)) ,
  (CharArray.seg keys 0 (size_count + 1 ) (app (keys_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ (max_count > 0) ” 
  &&  “ ((Znth ch count_list 0) = max_count) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (ch < 256) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 256) ” 
  &&  “ (0 <= size_count) ” 
  &&  “ (size_count <= ch) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix ) ” 
  &&  “ ((Zlength (keys_prefix)) = size_count) ” 
  &&  “ (out <> 0) ”
  &&  (((( &( "count" ) ) + (ch * sizeof(INT)))) # Int  |-> (Znth ch count_list 0))
  **  (IntArray.missing_i ( &( "count" ) ) ch 0 256 count_list )
  **  (CharArray.seg keys 0 (size_count + 1 ) (app (keys_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
.

Definition histogram_partial_solve_wit_12 := 
forall (input: (@list Z)) (out: Z) (values: Z) (keys: Z) (test: Z) (keys_prefix: (@list Z)) (values_prefix: (@list Z)) (size_count: Z) (ch: Z) (count_list: (@list Z)) (max_count: Z) (PreH1 : (max_count > 0)) (PreH2 : ((Znth ch count_list 0) = max_count)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (ch < 256)) (PreH5 : (problem_111_scan_state_z input (string_length (input)) count_list max_count )) (PreH6 : (0 <= ch)) (PreH7 : (ch <= 256)) (PreH8 : (0 <= size_count)) (PreH9 : (size_count <= ch)) (PreH10 : (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix )) (PreH11 : ((Zlength (keys_prefix)) = size_count)) (PreH12 : (out <> 0)) ,
  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 (size_count + 1 ) (app (keys_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  (IntArray.undef_seg values size_count 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
|--
  “ (max_count > 0) ” 
  &&  “ ((Znth ch count_list 0) = max_count) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (ch < 256) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) count_list max_count ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 256) ” 
  &&  “ (0 <= size_count) ” 
  &&  “ (size_count <= ch) ” 
  &&  “ (problem_111_output_prefix_z count_list max_count ch keys_prefix values_prefix ) ” 
  &&  “ ((Zlength (keys_prefix)) = size_count) ” 
  &&  “ (out <> 0) ”
  &&  (((values + (size_count * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg values (size_count + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 count_list )
  **  (CharArray.seg keys 0 (size_count + 1 ) (app (keys_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size_count + 1 ) 256 )
  **  (CharArray.full test ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.seg values 0 size_count values_prefix )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_count)
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.
Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_histogram_safety_wit_1 : histogram_safety_wit_1.
Axiom proof_of_histogram_safety_wit_2 : histogram_safety_wit_2.
Axiom proof_of_histogram_safety_wit_3 : histogram_safety_wit_3.
Axiom proof_of_histogram_safety_wit_4 : histogram_safety_wit_4.
Axiom proof_of_histogram_safety_wit_5 : histogram_safety_wit_5.
Axiom proof_of_histogram_safety_wit_6 : histogram_safety_wit_6.
Axiom proof_of_histogram_safety_wit_7 : histogram_safety_wit_7.
Axiom proof_of_histogram_safety_wit_8 : histogram_safety_wit_8.
Axiom proof_of_histogram_safety_wit_9 : histogram_safety_wit_9.
Axiom proof_of_histogram_safety_wit_10 : histogram_safety_wit_10.
Axiom proof_of_histogram_safety_wit_11 : histogram_safety_wit_11.
Axiom proof_of_histogram_safety_wit_12 : histogram_safety_wit_12.
Axiom proof_of_histogram_safety_wit_13 : histogram_safety_wit_13.
Axiom proof_of_histogram_safety_wit_14 : histogram_safety_wit_14.
Axiom proof_of_histogram_safety_wit_15 : histogram_safety_wit_15.
Axiom proof_of_histogram_safety_wit_16 : histogram_safety_wit_16.
Axiom proof_of_histogram_safety_wit_17 : histogram_safety_wit_17.
Axiom proof_of_histogram_safety_wit_18 : histogram_safety_wit_18.
Axiom proof_of_histogram_safety_wit_19 : histogram_safety_wit_19.
Axiom proof_of_histogram_safety_wit_20 : histogram_safety_wit_20.
Axiom proof_of_histogram_safety_wit_21 : histogram_safety_wit_21.
Axiom proof_of_histogram_safety_wit_22 : histogram_safety_wit_22.
Axiom proof_of_histogram_safety_wit_23 : histogram_safety_wit_23.
Axiom proof_of_histogram_safety_wit_24 : histogram_safety_wit_24.
Axiom proof_of_histogram_safety_wit_25 : histogram_safety_wit_25.
Axiom proof_of_histogram_safety_wit_26 : histogram_safety_wit_26.
Axiom proof_of_histogram_safety_wit_27 : histogram_safety_wit_27.
Axiom proof_of_histogram_safety_wit_28 : histogram_safety_wit_28.
Axiom proof_of_histogram_safety_wit_29 : histogram_safety_wit_29.
Axiom proof_of_histogram_entail_wit_1 : histogram_entail_wit_1.
Axiom proof_of_histogram_entail_wit_2 : histogram_entail_wit_2.
Axiom proof_of_histogram_entail_wit_3 : histogram_entail_wit_3.
Axiom proof_of_histogram_entail_wit_4_1 : histogram_entail_wit_4_1.
Axiom proof_of_histogram_entail_wit_4_2 : histogram_entail_wit_4_2.
Axiom proof_of_histogram_entail_wit_4_3 : histogram_entail_wit_4_3.
Axiom proof_of_histogram_entail_wit_4_4 : histogram_entail_wit_4_4.
Axiom proof_of_histogram_entail_wit_4_5 : histogram_entail_wit_4_5.
Axiom proof_of_histogram_entail_wit_5 : histogram_entail_wit_5.
Axiom proof_of_histogram_entail_wit_6 : histogram_entail_wit_6.
Axiom proof_of_histogram_entail_wit_7_1 : histogram_entail_wit_7_1.
Axiom proof_of_histogram_entail_wit_7_2 : histogram_entail_wit_7_2.
Axiom proof_of_histogram_entail_wit_7_3 : histogram_entail_wit_7_3.
Axiom proof_of_histogram_entail_wit_8 : histogram_entail_wit_8.
Axiom proof_of_histogram_return_wit_1 : histogram_return_wit_1.
Axiom proof_of_histogram_partial_solve_wit_1 : histogram_partial_solve_wit_1.
Axiom proof_of_histogram_partial_solve_wit_2_pure : histogram_partial_solve_wit_2_pure.
Axiom proof_of_histogram_partial_solve_wit_2 : histogram_partial_solve_wit_2.
Axiom proof_of_histogram_partial_solve_wit_3_pure : histogram_partial_solve_wit_3_pure.
Axiom proof_of_histogram_partial_solve_wit_3 : histogram_partial_solve_wit_3.
Axiom proof_of_histogram_partial_solve_wit_4 : histogram_partial_solve_wit_4.
Axiom proof_of_histogram_partial_solve_wit_5 : histogram_partial_solve_wit_5.
Axiom proof_of_histogram_partial_solve_wit_6 : histogram_partial_solve_wit_6.
Axiom proof_of_histogram_partial_solve_wit_7 : histogram_partial_solve_wit_7.
Axiom proof_of_histogram_partial_solve_wit_8 : histogram_partial_solve_wit_8.
Axiom proof_of_histogram_partial_solve_wit_9 : histogram_partial_solve_wit_9.
Axiom proof_of_histogram_partial_solve_wit_10 : histogram_partial_solve_wit_10.
Axiom proof_of_histogram_partial_solve_wit_11 : histogram_partial_solve_wit_11.
Axiom proof_of_histogram_partial_solve_wit_12 : histogram_partial_solve_wit_12.

End VC_Correct.
