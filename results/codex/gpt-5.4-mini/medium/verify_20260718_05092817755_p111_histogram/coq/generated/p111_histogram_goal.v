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
  ((( &( "i" ) )) # Int  |->_)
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
forall (test_pre: Z) (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= 256)) (PreH3 : (max = 0)) (PreH4 : (size = 0)) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) (PreH9 : (out <> 0)) (PreH10 : (keys <> 0)) (PreH11 : (values <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg ( &( "count" ) ) 0 i (sublist (0) (i) ((counts_at_111 (input) (0)))) )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition histogram_safety_wit_8 := 
forall (test_pre: Z) (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (i < 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (max = 0)) (PreH5 : (size = 0)) (PreH6 : (valid_string input )) (PreH7 : ((string_length (input)) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH9 : (problem_111_pre_z input )) (PreH10 : (out <> 0)) (PreH11 : (keys <> 0)) (PreH12 : (values <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg ( &( "count" ) ) 0 i (sublist (0) (i) ((counts_at_111 (input) (0)))) )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_9 := 
forall (test_pre: Z) (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (IntArray.seg ( &( "count" ) ) 0 (i + 1 ) (app ((sublist (0) (i) ((counts_at_111 (input) (0))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_seg ( &( "count" ) ) (i + 1 ) 256 )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_10 := 
forall (test_pre: Z) (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (i >= 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (max = 0)) (PreH5 : (size = 0)) (PreH6 : (valid_string input )) (PreH7 : ((string_length (input)) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH9 : (problem_111_pre_z input )) (PreH10 : (out <> 0)) (PreH11 : (keys <> 0)) (PreH12 : (values <> 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg ( &( "count" ) ) 0 i (sublist (0) (i) ((counts_at_111 (input) (0)))) )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_11 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= (string_length (input)))) (PreH3 : (size = 0)) (PreH4 : (valid_string input )) (PreH5 : ((string_length (input)) < INT_MAX)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH7 : (problem_111_pre_z input )) (PreH8 : (out <> 0)) (PreH9 : (keys <> 0)) (PreH10 : (values <> 0)) (PreH11 : (problem_111_scan_state_z input i counts max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_12 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) <> 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= (string_length (input)))) (PreH4 : (size = 0)) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) (PreH9 : (out <> 0)) (PreH10 : (keys <> 0)) (PreH11 : (values <> 0)) (PreH12 : (problem_111_scan_state_z input i counts max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition histogram_safety_wit_13 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) <> 32)) (PreH2 : ((Znth i (c_string (input)) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (size = 0)) (PreH6 : (valid_string input )) (PreH7 : ((string_length (input)) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH9 : (problem_111_pre_z input )) (PreH10 : (out <> 0)) (PreH11 : (keys <> 0)) (PreH12 : (values <> 0)) (PreH13 : (problem_111_scan_state_z input i counts max )) ,
  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_14 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= (Znth i (c_string (input)) 0))) (PreH2 : ((Znth i (c_string (input)) 0) <> 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) (PreH14 : (problem_111_scan_state_z input i counts max )) ,
  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition histogram_safety_wit_15 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) ”
) \/
(
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) ”
).

Definition histogram_safety_wit_15_split_goal_1 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 ) <= INT_MAX) ”
.

Definition histogram_safety_wit_15_split_goal_2 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((INT_MIN) <= ((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) ”
.

Definition histogram_safety_wit_16 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "current" ) )) # Int  |-> (Znth i (c_string (input)) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition histogram_safety_wit_17 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) 0) > max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) 0))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_18 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) 0) <= max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_19 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 > (Znth i (c_string (input)) 0))) (PreH2 : ((Znth i (c_string (input)) 0) <> 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) (PreH14 : (problem_111_scan_state_z input i counts max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_20 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) >= 256)) (PreH2 : (0 <= (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (size = 0)) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys <> 0)) (PreH14 : (values <> 0)) (PreH15 : (problem_111_scan_state_z input i counts max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_21 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) = 32)) (PreH2 : ((Znth i (c_string (input)) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (size = 0)) (PreH6 : (valid_string input )) (PreH7 : ((string_length (input)) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH9 : (problem_111_pre_z input )) (PreH10 : (out <> 0)) (PreH11 : (keys <> 0)) (PreH12 : (values <> 0)) (PreH13 : (problem_111_scan_state_z input i counts max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_22 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= (string_length (input)))) (PreH4 : (size = 0)) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) (PreH9 : (out <> 0)) (PreH10 : (keys <> 0)) (PreH11 : (values <> 0)) (PreH12 : (problem_111_scan_state_z input i counts max )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_23 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= 256)) (PreH3 : (0 <= size)) (PreH4 : (size <= i)) (PreH5 : (size = (Zlength (key_list)))) (PreH6 : (size = (Zlength (value_list)))) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) (PreH14 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH15 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition histogram_safety_wit_24 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : ((Znth i counts 0) = max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (i < 256)) (PreH4 : (0 <= i)) (PreH5 : (i <= 256)) (PreH6 : (0 <= size)) (PreH7 : (size <= i)) (PreH8 : (size = (Zlength (key_list)))) (PreH9 : (size = (Zlength (value_list)))) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH18 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition histogram_safety_wit_25 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list)))) (PreH10 : (size = (Zlength (value_list)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH19 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (IntArray.seg values 0 (size + 1 ) (app (value_list) ((cons ((Znth i counts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg values (size + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 (size + 1 ) (app (key_list) ((cons (i) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
|--
  “ ((size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (size + 1 )) ”
.

Definition histogram_safety_wit_26 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list)))) (PreH10 : (size = (Zlength (value_list)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH19 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (IntArray.seg values 0 (size + 1 ) (app (value_list) ((cons ((Znth i counts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg values (size + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 (size + 1 ) (app (key_list) ((cons (i) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition histogram_safety_wit_27 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list)))) (PreH10 : (size = (Zlength (value_list)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH19 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (IntArray.seg values 0 (size + 1 ) (app (value_list) ((cons ((Znth i counts 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg values (size + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 (size + 1 ) (app (key_list) ((cons (i) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "size" ) )) # Int  |-> (size + 1 ))
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_28 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : ((Znth i counts 0) <> max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (i < 256)) (PreH4 : (0 <= i)) (PreH5 : (i <= 256)) (PreH6 : (0 <= size)) (PreH7 : (size <= i)) (PreH8 : (size = (Zlength (key_list)))) (PreH9 : (size = (Zlength (value_list)))) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH18 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition histogram_safety_wit_29 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (max <= 0)) (PreH2 : ((Znth i counts 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list)))) (PreH10 : (size = (Zlength (value_list)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH19 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "size" ) )) # Int  |-> size)
  **  ((( &( "test" ) )) # Ptr  |-> test_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "values" ) )) # Ptr  |-> values)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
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
  “ (0 <= 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ”
  &&  (store_string test_pre input )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> retval_3)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg ( &( "count" ) ) 0 0 (sublist (0) (0) ((counts_at_111 (input) (0)))) )
  **  (IntArray.undef_seg ( &( "count" ) ) 0 256 )
  **  (CharArray.undef_full retval_2 256 )
  **  (IntArray.undef_full retval_3 256 )
) \/
(
forall (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
|--
  “ ((sublist (0) (0) ((counts_at_111 (input) (0)))) = (@nil Z)) ”
  &&  (CharArray.undef_full retval_2 256 )
  **  (IntArray.undef_full retval_3 256 )
).

Definition histogram_entail_wit_1_split_goal_1 := 
forall (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
|--
  “ ((sublist (0) (0) ((counts_at_111 (input) (0)))) = (@nil Z)) ”
.

Definition histogram_entail_wit_1_split_goal_spatial := 
forall (input: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= ((string_length (input)) + 1 ))) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) ,
  (IntArray.undef_full retval_3 256 )
  **  (CharArray.undef_full retval_2 256 )
|--
  (CharArray.undef_full retval_2 256 )
  **  (IntArray.undef_full retval_3 256 )
.

Definition histogram_entail_wit_2 := 
(
forall (test_pre: Z) (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (IntArray.seg ( &( "count" ) ) 0 (i + 1 ) (app ((sublist (0) (i) ((counts_at_111 (input) (0))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_seg ( &( "count" ) ) (i + 1 ) 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ (max = 0) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg ( &( "count" ) ) 0 (i + 1 ) (sublist (0) ((i + 1 )) ((counts_at_111 (input) (0)))) )
  **  (IntArray.undef_seg ( &( "count" ) ) (i + 1 ) 256 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
) \/
(
forall (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((app ((sublist (0) (i) ((counts_at_111 (input) (0))))) ((cons (0) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((counts_at_111 (input) (0))))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_2_split_goal_1 := 
forall (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((app ((sublist (0) (i) ((counts_at_111 (input) (0))))) ((cons (0) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((counts_at_111 (input) (0))))) ”
.

Definition histogram_entail_wit_2_split_goal_spatial := 
forall (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i < 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_3 := 
(
forall (test_pre: Z) (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (i >= 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (max = 0)) (PreH5 : (size = 0)) (PreH6 : (valid_string input )) (PreH7 : ((string_length (input)) < INT_MAX)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH9 : (problem_111_pre_z input )) (PreH10 : (out <> 0)) (PreH11 : (keys <> 0)) (PreH12 : (values <> 0)) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg ( &( "count" ) ) 0 i (sublist (0) (i) ((counts_at_111 (input) (0)))) )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  EX (counts: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input 0 counts max ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
) \/
(
forall (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i >= 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input 0 (sublist (0) (i) ((counts_at_111 (input) (0)))) max ) ” 
  &&  “ (0 <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_3_split_goal_1 := 
forall (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i >= 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input 0 (sublist (0) (i) ((counts_at_111 (input) (0)))) max ) ”
.

Definition histogram_entail_wit_3_split_goal_2 := 
forall (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i >= 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= (string_length (input))) ”
.

Definition histogram_entail_wit_3_split_goal_spatial := 
forall (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (i >= 256)) (PreH3 : (0 <= i)) (PreH4 : (i <= 256)) (PreH5 : (max = 0)) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_1 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) > max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  EX (counts: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) counts (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) > max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) ) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_1_split_goal_1 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) > max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) ) ”
.

Definition histogram_entail_wit_4_1_split_goal_2 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) > max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_1_split_goal_spatial := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) > max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_2 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) <= max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  EX (counts: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) counts max ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) <= max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) max ) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_2_split_goal_1 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) <= max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) max ) ”
.

Definition histogram_entail_wit_4_2_split_goal_2 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) <= max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_2_split_goal_spatial := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts_2 0) + 1 )) (counts_2)) 0) <= max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_3 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 > (Znth i (c_string (input)) 0))) (PreH2 : ((Znth i (c_string (input)) 0) <> 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) (PreH14 : (problem_111_scan_state_z input i counts_2 max )) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  EX (counts: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) counts max ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (size = 0)) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys <> 0)) (PreH14 : (values <> 0)) (PreH15 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) counts_2 max ) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_3_split_goal_1 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (size = 0)) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys <> 0)) (PreH14 : (values <> 0)) (PreH15 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) counts_2 max ) ”
.

Definition histogram_entail_wit_4_3_split_goal_2 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (size = 0)) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys <> 0)) (PreH14 : (values <> 0)) (PreH15 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_3_split_goal_spatial := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : (0 > (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (size = 0)) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys <> 0)) (PreH14 : (values <> 0)) (PreH15 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_4 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) >= 256)) (PreH2 : (0 <= (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (size = 0)) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys <> 0)) (PreH14 : (values <> 0)) (PreH15 : (problem_111_scan_state_z input i counts_2 max )) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  EX (counts: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) counts max ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) counts_2 max ) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_4_split_goal_1 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) counts_2 max ) ”
.

Definition histogram_entail_wit_4_4_split_goal_2 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_4_split_goal_spatial := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) >= 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_4_5 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) = 32)) (PreH2 : ((Znth i (c_string (input)) 0) <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (size = 0)) (PreH6 : (valid_string input )) (PreH7 : ((string_length (input)) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH9 : (problem_111_pre_z input )) (PreH10 : (out <> 0)) (PreH11 : (keys <> 0)) (PreH12 : (values <> 0)) (PreH13 : (problem_111_scan_state_z input i counts_2 max )) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  EX (counts: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (i + 1 ) counts max ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) (PreH14 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) counts_2 max ) ” 
  &&  “ ((i + 1 ) <= (string_length (input))) ”
  &&  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
).

Definition histogram_entail_wit_4_5_split_goal_1 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) (PreH14 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (problem_111_scan_state_z input (i + 1 ) counts_2 max ) ”
.

Definition histogram_entail_wit_4_5_split_goal_2 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) (PreH14 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((i + 1 ) <= (string_length (input))) ”
.

Definition histogram_entail_wit_4_5_split_goal_spatial := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 32)) (PreH3 : ((Znth i (c_string (input)) 0) <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= (string_length (input)))) (PreH6 : (size = 0)) (PreH7 : (valid_string input )) (PreH8 : ((string_length (input)) < INT_MAX)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH10 : (problem_111_pre_z input )) (PreH11 : (out <> 0)) (PreH12 : (keys <> 0)) (PreH13 : (values <> 0)) (PreH14 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_entail_wit_5 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) = 0)) (PreH2 : (0 <= i)) (PreH3 : (i <= (string_length (input)))) (PreH4 : (size = 0)) (PreH5 : (valid_string input )) (PreH6 : ((string_length (input)) < INT_MAX)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH8 : (problem_111_pre_z input )) (PreH9 : (out <> 0)) (PreH10 : (keys <> 0)) (PreH11 : (values <> 0)) (PreH12 : (problem_111_scan_state_z input i counts_2 max )) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts_2 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  EX (counts: (@list Z))  (value_list: (@list Z))  (key_list: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= 0) ” 
  &&  “ (size = (Zlength (key_list))) ” 
  &&  “ (size = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts max ) ” 
  &&  “ (problem_111_output_prefix_z counts max 0 key_list value_list ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) = 0)) (PreH3 : (0 <= i)) (PreH4 : (i <= (string_length (input)))) (PreH5 : (size = 0)) (PreH6 : (valid_string input )) (PreH7 : ((string_length (input)) < INT_MAX)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (string_length (input)))) -> ((0 <= (Znth (k_2) (input) (0))) /\ ((Znth (k_2) (input) (0)) < 256)))) (PreH9 : (problem_111_pre_z input )) (PreH10 : (out <> 0)) (PreH11 : (keys <> 0)) (PreH12 : (values <> 0)) (PreH13 : (problem_111_scan_state_z input i counts_2 max )) ,
  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  EX (value_list: (@list Z))  (key_list: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= 0) ” 
  &&  “ (size = (Zlength (key_list))) ” 
  &&  “ (size = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts_2 max ) ” 
  &&  “ (problem_111_output_prefix_z counts_2 max 0 key_list value_list ) ”
  &&  (CharArray.undef_full keys 256 )
  **  (CharArray.seg keys 0 size key_list )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
).

Definition histogram_entail_wit_6_1 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (IntArray.seg values 0 (size + 1 ) (app (value_list_2) ((cons ((Znth i counts_2 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg values (size + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 counts_2 )
  **  (CharArray.seg keys 0 (size + 1 ) (app (key_list_2) ((cons (i) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
|--
  EX (counts: (@list Z))  (value_list: (@list Z))  (key_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ (0 <= (size + 1 )) ” 
  &&  “ ((size + 1 ) <= (i + 1 )) ” 
  &&  “ ((size + 1 ) = (Zlength (key_list))) ” 
  &&  “ ((size + 1 ) = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts max ) ” 
  &&  “ (problem_111_output_prefix_z counts max (i + 1 ) key_list value_list ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (size + 1 ))
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 (size + 1 ) key_list )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (IntArray.seg values 0 (size + 1 ) value_list )
  **  (IntArray.undef_seg values (size + 1 ) 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  TT && emp 
|--
  “ (size = (size + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ (0 <= (size + 1 )) ” 
  &&  “ ((size + 1 ) <= (i + 1 )) ” 
  &&  “ ((size + 1 ) = (Zlength ((app (key_list_2) ((cons (i) ((@nil Z)))))))) ” 
  &&  “ ((size + 1 ) = (Zlength ((app (value_list_2) ((cons ((Znth i counts_2 0)) ((@nil Z)))))))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts_2 max ) ” 
  &&  “ (problem_111_output_prefix_z counts_2 max (i + 1 ) (app (key_list_2) ((cons (i) ((@nil Z))))) (app (value_list_2) ((cons ((Znth i counts_2 0)) ((@nil Z))))) ) ”
  &&  emp
).

Definition histogram_entail_wit_6_1_split_goal_1 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (size = (size + 1 ))
.

Definition histogram_entail_wit_6_1_split_goal_2 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (0 <= (i + 1 ))
.

Definition histogram_entail_wit_6_1_split_goal_3 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  ((i + 1 ) <= 256)
.

Definition histogram_entail_wit_6_1_split_goal_4 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (0 <= (size + 1 ))
.

Definition histogram_entail_wit_6_1_split_goal_5 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  ((size + 1 ) <= (i + 1 ))
.

Definition histogram_entail_wit_6_1_split_goal_6 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  ((size + 1 ) = (Zlength ((app (key_list_2) ((cons (i) ((@nil Z))))))))
.

Definition histogram_entail_wit_6_1_split_goal_7 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  ((size + 1 ) = (Zlength ((app (value_list_2) ((cons ((Znth i counts_2 0)) ((@nil Z))))))))
.

Definition histogram_entail_wit_6_1_split_goal_8 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (valid_string input )
.

Definition histogram_entail_wit_6_1_split_goal_9 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  ((string_length (input)) < INT_MAX)
.

Definition histogram_entail_wit_6_1_split_goal_10 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))
.

Definition histogram_entail_wit_6_1_split_goal_11 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (problem_111_pre_z input )
.

Definition histogram_entail_wit_6_1_split_goal_12 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (out <> 0)
.

Definition histogram_entail_wit_6_1_split_goal_13 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (keys <> 0)
.

Definition histogram_entail_wit_6_1_split_goal_14 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (values <> 0)
.

Definition histogram_entail_wit_6_1_split_goal_15 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (problem_111_scan_state_z input (string_length (input)) counts_2 max )
.

Definition histogram_entail_wit_6_1_split_goal_16 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (problem_111_output_prefix_z counts_2 max (i + 1 ) (app (key_list_2) ((cons (i) ((@nil Z))))) (app (value_list_2) ((cons ((Znth i counts_2 0)) ((@nil Z))))) )
.

Definition histogram_entail_wit_6_2 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : ((Znth i counts_2 0) <> max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (i < 256)) (PreH4 : (0 <= i)) (PreH5 : (i <= 256)) (PreH6 : (0 <= size)) (PreH7 : (size <= i)) (PreH8 : (size = (Zlength (key_list_2)))) (PreH9 : (size = (Zlength (value_list_2)))) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH18 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (IntArray.full ( &( "count" ) ) 256 counts_2 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list_2 )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list_2 )
  **  (IntArray.undef_seg values size 256 )
|--
  EX (counts: (@list Z))  (value_list: (@list Z))  (key_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= (i + 1 )) ” 
  &&  “ (size = (Zlength (key_list))) ” 
  &&  “ (size = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts max ) ” 
  &&  “ (problem_111_output_prefix_z counts max (i + 1 ) key_list value_list ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : ((Znth i counts_2 0) <> max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (i < 256)) (PreH4 : (0 <= i)) (PreH5 : (i <= 256)) (PreH6 : (0 <= size)) (PreH7 : (size <= i)) (PreH8 : (size = (Zlength (key_list_2)))) (PreH9 : (size = (Zlength (value_list_2)))) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH18 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  TT && emp 
|--
  “ (problem_111_output_prefix_z counts_2 max (i + 1 ) key_list_2 value_list_2 ) ”
  &&  emp
).

Definition histogram_entail_wit_6_2_split_goal_1 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : ((Znth i counts_2 0) <> max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : (i < 256)) (PreH4 : (0 <= i)) (PreH5 : (i <= 256)) (PreH6 : (0 <= size)) (PreH7 : (size <= i)) (PreH8 : (size = (Zlength (key_list_2)))) (PreH9 : (size = (Zlength (value_list_2)))) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH18 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (problem_111_output_prefix_z counts_2 max (i + 1 ) key_list_2 value_list_2 )
.

Definition histogram_entail_wit_6_3 := 
(
forall (test_pre: Z) (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max <= 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (IntArray.full ( &( "count" ) ) 256 counts_2 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list_2 )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list_2 )
  **  (IntArray.undef_seg values size 256 )
|--
  EX (counts: (@list Z))  (value_list: (@list Z))  (key_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= (i + 1 )) ” 
  &&  “ (size = (Zlength (key_list))) ” 
  &&  “ (size = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts max ) ” 
  &&  “ (problem_111_output_prefix_z counts max (i + 1 ) key_list value_list ) ”
  &&  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
) \/
(
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max <= 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  TT && emp 
|--
  “ (problem_111_output_prefix_z counts_2 max (i + 1 ) key_list_2 value_list_2 ) ”
  &&  emp
).

Definition histogram_entail_wit_6_3_split_goal_1 := 
forall (input: (@list Z)) (counts_2: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size: Z) (i: Z) (PreH1 : (max <= 0)) (PreH2 : ((Znth i counts_2 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list_2)))) (PreH10 : (size = (Zlength (value_list_2)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts_2 max )) (PreH19 : (problem_111_output_prefix_z counts_2 max i key_list_2 value_list_2 )) ,
  (problem_111_output_prefix_z counts_2 max (i + 1 ) key_list_2 value_list_2 )
.

Definition histogram_return_wit_1 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values_2: Z) (keys_2: Z) (out: Z) (value_list_2: (@list Z)) (key_list_2: (@list Z)) (size_2: Z) (i: Z) (PreH1 : (i >= 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (0 <= size_2)) (PreH5 : (size_2 <= i)) (PreH6 : (size_2 = (Zlength (key_list_2)))) (PreH7 : (size_2 = (Zlength (value_list_2)))) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys_2 <> 0)) (PreH14 : (values_2 <> 0)) (PreH15 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH16 : (problem_111_output_prefix_z counts max i key_list_2 value_list_2 )) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size_2)
  **  (CharArray.seg keys_2 0 size_2 key_list_2 )
  **  (CharArray.undef_seg keys_2 size_2 256 )
  **  (IntArray.seg values_2 0 size_2 value_list_2 )
  **  (IntArray.undef_seg values_2 size_2 256 )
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
forall (test_pre: Z) (input: (@list Z)) (values: Z) (keys: Z) (out: Z) (size: Z) (max: Z) (i: Z) (PreH1 : (i < 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (max = 0)) (PreH5 : (size = 0)) (PreH6 : (valid_string input )) (PreH7 : ((string_length (input)) < INT_MAX)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH9 : (problem_111_pre_z input )) (PreH10 : (out <> 0)) (PreH11 : (keys <> 0)) (PreH12 : (values <> 0)) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg ( &( "count" ) ) 0 i (sublist (0) (i) ((counts_at_111 (input) (0)))) )
  **  (IntArray.undef_seg ( &( "count" ) ) i 256 )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ (max = 0) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ”
  &&  (((( &( "count" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.undef_seg ( &( "count" ) ) (i + 1 ) 256 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg ( &( "count" ) ) 0 i (sublist (0) (i) ((counts_at_111 (input) (0)))) )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_partial_solve_wit_5 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth i (c_string (input)) 0) < 256)) (PreH2 : (0 <= (Znth i (c_string (input)) 0))) (PreH3 : ((Znth i (c_string (input)) 0) <> 32)) (PreH4 : ((Znth i (c_string (input)) 0) <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= (string_length (input)))) (PreH7 : (size = 0)) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys <> 0)) (PreH14 : (values <> 0)) (PreH15 : (problem_111_scan_state_z input i counts max )) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ ((Znth i (c_string (input)) 0) < 256) ” 
  &&  “ (0 <= (Znth i (c_string (input)) 0)) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 32) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input i counts max ) ”
  &&  (((( &( "count" ) ) + ((Znth i (c_string (input)) 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i (c_string (input)) 0) counts 0))
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i (c_string (input)) 0) 0 256 counts )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_partial_solve_wit_6 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ ((Znth i (c_string (input)) 0) < 256) ” 
  &&  “ (0 <= (Znth i (c_string (input)) 0)) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 32) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input i counts max ) ”
  &&  (((( &( "count" ) ) + ((Znth i (c_string (input)) 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i (c_string (input)) 0) 0 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_partial_solve_wit_7 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : (0 <= ((string_length (input)) + 1 ))) (PreH2 : ((Znth i (c_string (input)) 0) < 256)) (PreH3 : (0 <= (Znth i (c_string (input)) 0))) (PreH4 : ((Znth i (c_string (input)) 0) <> 32)) (PreH5 : ((Znth i (c_string (input)) 0) <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i <= (string_length (input)))) (PreH8 : (size = 0)) (PreH9 : (valid_string input )) (PreH10 : ((string_length (input)) < INT_MAX)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH12 : (problem_111_pre_z input )) (PreH13 : (out <> 0)) (PreH14 : (keys <> 0)) (PreH15 : (values <> 0)) (PreH16 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ ((Znth i (c_string (input)) 0) < 256) ” 
  &&  “ (0 <= (Znth i (c_string (input)) 0)) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 32) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input i counts max ) ”
  &&  (((( &( "count" ) ) + ((Znth i (c_string (input)) 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) 0))
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i (c_string (input)) 0) 0 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_partial_solve_wit_8 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (size: Z) (i: Z) (PreH1 : ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) 0) > max)) (PreH2 : (0 <= ((string_length (input)) + 1 ))) (PreH3 : ((Znth i (c_string (input)) 0) < 256)) (PreH4 : (0 <= (Znth i (c_string (input)) 0))) (PreH5 : ((Znth i (c_string (input)) 0) <> 32)) (PreH6 : ((Znth i (c_string (input)) 0) <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i <= (string_length (input)))) (PreH9 : (size = 0)) (PreH10 : (valid_string input )) (PreH11 : ((string_length (input)) < INT_MAX)) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH13 : (problem_111_pre_z input )) (PreH14 : (out <> 0)) (PreH15 : (keys <> 0)) (PreH16 : (values <> 0)) (PreH17 : (problem_111_scan_state_z input i counts max )) ,
  (IntArray.full ( &( "count" ) ) 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
|--
  “ ((Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) 0) > max) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ ((Znth i (c_string (input)) 0) < 256) ” 
  &&  “ (0 <= (Znth i (c_string (input)) 0)) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 32) ” 
  &&  “ ((Znth i (c_string (input)) 0) <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (string_length (input))) ” 
  &&  “ (size = 0) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input i counts max ) ”
  &&  (((( &( "count" ) ) + ((Znth i (c_string (input)) 0) * sizeof(INT)))) # Int  |-> (Znth (Znth i (c_string (input)) 0) (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) 0))
  **  (IntArray.missing_i ( &( "count" ) ) (Znth i (c_string (input)) 0) 0 256 (replace_Znth ((Znth i (c_string (input)) 0)) (((Znth (Znth i (c_string (input)) 0) counts 0) + 1 )) (counts)) )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.undef_full keys 256 )
  **  (IntArray.undef_full values 256 )
.

Definition histogram_partial_solve_wit_9 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (i < 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : (0 <= size)) (PreH5 : (size <= i)) (PreH6 : (size = (Zlength (key_list)))) (PreH7 : (size = (Zlength (value_list)))) (PreH8 : (valid_string input )) (PreH9 : ((string_length (input)) < INT_MAX)) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH11 : (problem_111_pre_z input )) (PreH12 : (out <> 0)) (PreH13 : (keys <> 0)) (PreH14 : (values <> 0)) (PreH15 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH16 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (store_string test_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
|--
  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= i) ” 
  &&  “ (size = (Zlength (key_list))) ” 
  &&  “ (size = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts max ) ” 
  &&  “ (problem_111_output_prefix_z counts max i key_list value_list ) ”
  &&  (((( &( "count" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i counts 0))
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  (IntArray.missing_i ( &( "count" ) ) i 0 256 counts )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
.

Definition histogram_partial_solve_wit_10 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list)))) (PreH10 : (size = (Zlength (value_list)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH19 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list )
  **  (CharArray.undef_seg keys size 256 )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
|--
  “ (max > 0) ” 
  &&  “ ((Znth i counts 0) = max) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= i) ” 
  &&  “ (size = (Zlength (key_list))) ” 
  &&  “ (size = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts max ) ” 
  &&  “ (problem_111_output_prefix_z counts max i key_list value_list ) ”
  &&  (((keys + (size * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i keys size size 256 )
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (CharArray.seg keys 0 size key_list )
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
.

Definition histogram_partial_solve_wit_11 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list)))) (PreH10 : (size = (Zlength (value_list)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH19 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (CharArray.seg keys 0 (size + 1 ) (app (key_list) ((cons (i) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
|--
  “ (max > 0) ” 
  &&  “ ((Znth i counts 0) = max) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= i) ” 
  &&  “ (size = (Zlength (key_list))) ” 
  &&  “ (size = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts max ) ” 
  &&  “ (problem_111_output_prefix_z counts max i key_list value_list ) ”
  &&  (((( &( "count" ) ) + (i * sizeof(INT)))) # Int  |-> (Znth i counts 0))
  **  (IntArray.missing_i ( &( "count" ) ) i 0 256 counts )
  **  (CharArray.seg keys 0 (size + 1 ) (app (key_list) ((cons (i) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
.

Definition histogram_partial_solve_wit_12 := 
forall (test_pre: Z) (input: (@list Z)) (counts: (@list Z)) (max: Z) (values: Z) (keys: Z) (out: Z) (value_list: (@list Z)) (key_list: (@list Z)) (size: Z) (i: Z) (PreH1 : (max > 0)) (PreH2 : ((Znth i counts 0) = max)) (PreH3 : (0 <= ((string_length (input)) + 1 ))) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : (0 <= size)) (PreH8 : (size <= i)) (PreH9 : (size = (Zlength (key_list)))) (PreH10 : (size = (Zlength (value_list)))) (PreH11 : (valid_string input )) (PreH12 : ((string_length (input)) < INT_MAX)) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256)))) (PreH14 : (problem_111_pre_z input )) (PreH15 : (out <> 0)) (PreH16 : (keys <> 0)) (PreH17 : (values <> 0)) (PreH18 : (problem_111_scan_state_z input (string_length (input)) counts max )) (PreH19 : (problem_111_output_prefix_z counts max i key_list value_list )) ,
  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 (size + 1 ) (app (key_list) ((cons (i) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg values 0 size value_list )
  **  (IntArray.undef_seg values size 256 )
|--
  “ (max > 0) ” 
  &&  “ ((Znth i counts 0) = max) ” 
  &&  “ (0 <= ((string_length (input)) + 1 )) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= i) ” 
  &&  “ (size = (Zlength (key_list))) ” 
  &&  “ (size = (Zlength (value_list))) ” 
  &&  “ (valid_string input ) ” 
  &&  “ ((string_length (input)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (string_length (input)))) -> ((0 <= (Znth (k) (input) (0))) /\ ((Znth (k) (input) (0)) < 256))) ” 
  &&  “ (problem_111_pre_z input ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (keys <> 0) ” 
  &&  “ (values <> 0) ” 
  &&  “ (problem_111_scan_state_z input (string_length (input)) counts max ) ” 
  &&  “ (problem_111_output_prefix_z counts max i key_list value_list ) ”
  &&  (((values + (size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg values (size + 1 ) 256 )
  **  (IntArray.full ( &( "count" ) ) 256 counts )
  **  (CharArray.seg keys 0 (size + 1 ) (app (key_list) ((cons (i) ((@nil Z))))) )
  **  (CharArray.undef_seg keys (size + 1 ) 256 )
  **  (CharArray.full test_pre ((string_length (input)) + 1 ) (c_string (input)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "keys")) # Ptr  |-> keys)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "values")) # Ptr  |-> values)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg values 0 size value_list )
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
Axiom proof_of_histogram_entail_wit_6_1 : histogram_entail_wit_6_1.
Axiom proof_of_histogram_entail_wit_6_2 : histogram_entail_wit_6_2.
Axiom proof_of_histogram_entail_wit_6_3 : histogram_entail_wit_6_3.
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
