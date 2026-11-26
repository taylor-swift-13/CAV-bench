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
Require Import p105_by_length.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
Require Import ptr_array_seg_strategy_goal.
Require Import ptr_array_seg_strategy_proof.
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

(*----- Function by_length -----*)

Definition by_length_safety_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |->_)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  ((( &( "two" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Three"%string))) ("Three"%string) )
  **  ((( &( "three" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Four"%string))) ("Four"%string) )
  **  ((( &( "four" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("Three"%string))) ("Three"%string) )
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Five"%string))) ("Five"%string) )
  **  ((( &( "five" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("Four"%string))) ("Four"%string) )
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Three"%string))) ("Three"%string) )
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Six"%string))) ("Six"%string) )
  **  ((( &( "six" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("Five"%string))) ("Five"%string) )
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Four"%string))) ("Four"%string) )
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Three"%string))) ("Three"%string) )
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Seven"%string))) ("Seven"%string) )
  **  ((( &( "seven" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("Six"%string))) ("Six"%string) )
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Five"%string))) ("Five"%string) )
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Four"%string))) ("Four"%string) )
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Three"%string))) ("Three"%string) )
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Eight"%string))) ("Eight"%string) )
  **  ((( &( "eight" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("Seven"%string))) ("Seven"%string) )
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Six"%string))) ("Six"%string) )
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Five"%string))) ("Five"%string) )
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Four"%string))) ("Four"%string) )
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Three"%string))) ("Three"%string) )
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Nine"%string))) ("Nine"%string) )
  **  ((( &( "nine" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("Eight"%string))) ("Eight"%string) )
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Seven"%string))) ("Seven"%string) )
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Six"%string))) ("Six"%string) )
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Five"%string))) ("Five"%string) )
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Four"%string))) ("Four"%string) )
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Three"%string))) ("Three"%string) )
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (arr_pre <> 0)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (GlobalStrings LitMap )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_3 arr_size_pre )
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_12 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 arr_size_pre )
  **  ((( &( "tmp" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_13 := 
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i < arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l = (sublist (0) (i) (input_l)))) ,
  (IntArray.seg tmp 0 (i + 1 ) (app (copied_l) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size )
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition by_length_safety_wit_14 := 
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i >= arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l = (sublist (0) (i) (input_l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.seg tmp 0 i copied_l )
  **  (IntArray.undef_seg tmp i arr_size )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition by_length_safety_wit_15 := 
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (arr_size = (Zlength (sorted_l)))) (PreH2 : (arr_size = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size)) (PreH4 : (arr_size < INT_MAX)) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (sorted_int_list_by 1 sorted_l )) (PreH7 : (i >= arr_size)) (PreH8 : (0 <= i)) (PreH9 : (i <= arr_size)) (PreH10 : (arr_size = (Zlength (input_l)))) (PreH11 : (0 <= arr_size)) (PreH12 : (arr_size < INT_MAX)) (PreH13 : (copied_l = (sublist (0) (i) (input_l)))) ,
  ((( &( "d" ) )) # Int  |->_)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.seg tmp 0 i copied_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_16 := 
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (PreH1 : (arr_size = (Zlength (sorted_l)))) (PreH2 : (arr_size = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size)) (PreH4 : (arr_size < INT_MAX)) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (sorted_int_list_by 1 sorted_l )) (PreH7 : (i >= arr_size)) (PreH8 : (0 <= i)) (PreH9 : (i <= arr_size)) (PreH10 : (arr_size = (Zlength (input_l)))) (PreH11 : (0 <= arr_size)) (PreH12 : (arr_size < INT_MAX)) (PreH13 : (copied_l = (sublist (0) (i) (input_l)))) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.seg tmp 0 i copied_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_17 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (d_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k < arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d_val)
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (((arr_size - 1 ) - k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((arr_size - 1 ) - k )) ”
.

Definition by_length_safety_wit_18 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (d_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k < arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d_val)
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((arr_size - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (arr_size - 1 )) ”
.

Definition by_length_safety_wit_19 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (d_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k < arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d_val)
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition by_length_safety_wit_20 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k < arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition by_length_safety_wit_21 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH2 : (k < arr_size)) (PreH3 : (arr_size = (Zlength (sorted_l)))) (PreH4 : (arr_size = (Zlength (sorted_full_l)))) (PreH5 : (sorted_int_list_by 1 sorted_l )) (PreH6 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH7 : (0 <= k)) (PreH8 : (k <= arr_size)) (PreH9 : (out_size <= k)) (PreH10 : (i = (arr_size - k ))) (PreH11 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH12 : (out_size = (Zlength (rows)))) (PreH13 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (9 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 9) ”
.

Definition by_length_safety_wit_22 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH3 : (k < arr_size)) (PreH4 : (arr_size = (Zlength (sorted_l)))) (PreH5 : (arr_size = (Zlength (sorted_full_l)))) (PreH6 : (sorted_int_list_by 1 sorted_l )) (PreH7 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH8 : (0 <= k)) (PreH9 : (k <= arr_size)) (PreH10 : (out_size <= k)) (PreH11 : (i = (arr_size - k ))) (PreH12 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH13 : (out_size = (Zlength (rows)))) (PreH14 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition by_length_safety_wit_23 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH4 : (k < arr_size)) (PreH5 : (arr_size = (Zlength (sorted_l)))) (PreH6 : (arr_size = (Zlength (sorted_full_l)))) (PreH7 : (sorted_int_list_by 1 sorted_l )) (PreH8 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size)) (PreH11 : (out_size <= k)) (PreH12 : (i = (arr_size - k ))) (PreH13 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH14 : (out_size = (Zlength (rows)))) (PreH15 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition by_length_safety_wit_24 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH5 : (k < arr_size)) (PreH6 : (arr_size = (Zlength (sorted_l)))) (PreH7 : (arr_size = (Zlength (sorted_full_l)))) (PreH8 : (sorted_int_list_by 1 sorted_l )) (PreH9 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH10 : (0 <= k)) (PreH11 : (k <= arr_size)) (PreH12 : (out_size <= k)) (PreH13 : (i = (arr_size - k ))) (PreH14 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition by_length_safety_wit_25 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH6 : (k < arr_size)) (PreH7 : (arr_size = (Zlength (sorted_l)))) (PreH8 : (arr_size = (Zlength (sorted_full_l)))) (PreH9 : (sorted_int_list_by 1 sorted_l )) (PreH10 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH11 : (0 <= k)) (PreH12 : (k <= arr_size)) (PreH13 : (out_size <= k)) (PreH14 : (i = (arr_size - k ))) (PreH15 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition by_length_safety_wit_26 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH7 : (k < arr_size)) (PreH8 : (arr_size = (Zlength (sorted_l)))) (PreH9 : (arr_size = (Zlength (sorted_full_l)))) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH12 : (0 <= k)) (PreH13 : (k <= arr_size)) (PreH14 : (out_size <= k)) (PreH15 : (i = (arr_size - k ))) (PreH16 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition by_length_safety_wit_27 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH8 : (k < arr_size)) (PreH9 : (arr_size = (Zlength (sorted_l)))) (PreH10 : (arr_size = (Zlength (sorted_full_l)))) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH13 : (0 <= k)) (PreH14 : (k <= arr_size)) (PreH15 : (out_size <= k)) (PreH16 : (i = (arr_size - k ))) (PreH17 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition by_length_safety_wit_28 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH9 : (k < arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l)))) (PreH11 : (arr_size = (Zlength (sorted_full_l)))) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition by_length_safety_wit_29 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH10 : (k < arr_size)) (PreH11 : (arr_size = (Zlength (sorted_l)))) (PreH12 : (arr_size = (Zlength (sorted_full_l)))) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH15 : (0 <= k)) (PreH16 : (k <= arr_size)) (PreH17 : (out_size <= k)) (PreH18 : (i = (arr_size - k ))) (PreH19 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition by_length_safety_wit_30 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 1)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH4 : (k < arr_size)) (PreH5 : (arr_size = (Zlength (sorted_l)))) (PreH6 : (arr_size = (Zlength (sorted_full_l)))) (PreH7 : (sorted_int_list_by 1 sorted_l )) (PreH8 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size)) (PreH11 : (out_size <= k)) (PreH12 : (i = (arr_size - k ))) (PreH13 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH14 : (out_size = (Zlength (rows)))) (PreH15 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (one_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_31 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 2)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH5 : (k < arr_size)) (PreH6 : (arr_size = (Zlength (sorted_l)))) (PreH7 : (arr_size = (Zlength (sorted_full_l)))) (PreH8 : (sorted_int_list_by 1 sorted_l )) (PreH9 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH10 : (0 <= k)) (PreH11 : (k <= arr_size)) (PreH12 : (out_size <= k)) (PreH13 : (i = (arr_size - k ))) (PreH14 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (two_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_32 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 3)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH6 : (k < arr_size)) (PreH7 : (arr_size = (Zlength (sorted_l)))) (PreH8 : (arr_size = (Zlength (sorted_full_l)))) (PreH9 : (sorted_int_list_by 1 sorted_l )) (PreH10 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH11 : (0 <= k)) (PreH12 : (k <= arr_size)) (PreH13 : (out_size <= k)) (PreH14 : (i = (arr_size - k ))) (PreH15 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (three_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_33 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 4)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH7 : (k < arr_size)) (PreH8 : (arr_size = (Zlength (sorted_l)))) (PreH9 : (arr_size = (Zlength (sorted_full_l)))) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH12 : (0 <= k)) (PreH13 : (k <= arr_size)) (PreH14 : (out_size <= k)) (PreH15 : (i = (arr_size - k ))) (PreH16 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (four_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_34 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 5)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH8 : (k < arr_size)) (PreH9 : (arr_size = (Zlength (sorted_l)))) (PreH10 : (arr_size = (Zlength (sorted_full_l)))) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH13 : (0 <= k)) (PreH14 : (k <= arr_size)) (PreH15 : (out_size <= k)) (PreH16 : (i = (arr_size - k ))) (PreH17 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (five_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_35 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 6)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH9 : (k < arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l)))) (PreH11 : (arr_size = (Zlength (sorted_full_l)))) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (six_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_36 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 7)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH10 : (k < arr_size)) (PreH11 : (arr_size = (Zlength (sorted_l)))) (PreH12 : (arr_size = (Zlength (sorted_full_l)))) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH15 : (0 <= k)) (PreH16 : (k <= arr_size)) (PreH17 : (out_size <= k)) (PreH18 : (i = (arr_size - k ))) (PreH19 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (seven_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_37 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l)))) (PreH13 : (arr_size = (Zlength (sorted_full_l)))) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (eight_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_38 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l)))) (PreH13 : (arr_size = (Zlength (sorted_full_l)))) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (nine_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_39 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 1)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH4 : (k < arr_size)) (PreH5 : (arr_size = (Zlength (sorted_l)))) (PreH6 : (arr_size = (Zlength (sorted_full_l)))) (PreH7 : (sorted_int_list_by 1 sorted_l )) (PreH8 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size)) (PreH11 : (out_size <= k)) (PreH12 : (i = (arr_size - k ))) (PreH13 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH14 : (out_size = (Zlength (rows)))) (PreH15 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (one_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_40 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 2)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH5 : (k < arr_size)) (PreH6 : (arr_size = (Zlength (sorted_l)))) (PreH7 : (arr_size = (Zlength (sorted_full_l)))) (PreH8 : (sorted_int_list_by 1 sorted_l )) (PreH9 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH10 : (0 <= k)) (PreH11 : (k <= arr_size)) (PreH12 : (out_size <= k)) (PreH13 : (i = (arr_size - k ))) (PreH14 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (two_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_41 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 3)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH6 : (k < arr_size)) (PreH7 : (arr_size = (Zlength (sorted_l)))) (PreH8 : (arr_size = (Zlength (sorted_full_l)))) (PreH9 : (sorted_int_list_by 1 sorted_l )) (PreH10 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH11 : (0 <= k)) (PreH12 : (k <= arr_size)) (PreH13 : (out_size <= k)) (PreH14 : (i = (arr_size - k ))) (PreH15 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (three_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_42 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 4)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH7 : (k < arr_size)) (PreH8 : (arr_size = (Zlength (sorted_l)))) (PreH9 : (arr_size = (Zlength (sorted_full_l)))) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH12 : (0 <= k)) (PreH13 : (k <= arr_size)) (PreH14 : (out_size <= k)) (PreH15 : (i = (arr_size - k ))) (PreH16 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (four_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_43 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 5)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH8 : (k < arr_size)) (PreH9 : (arr_size = (Zlength (sorted_l)))) (PreH10 : (arr_size = (Zlength (sorted_full_l)))) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH13 : (0 <= k)) (PreH14 : (k <= arr_size)) (PreH15 : (out_size <= k)) (PreH16 : (i = (arr_size - k ))) (PreH17 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (five_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_44 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 6)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH9 : (k < arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l)))) (PreH11 : (arr_size = (Zlength (sorted_full_l)))) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (six_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_45 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 7)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH10 : (k < arr_size)) (PreH11 : (arr_size = (Zlength (sorted_l)))) (PreH12 : (arr_size = (Zlength (sorted_full_l)))) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH15 : (0 <= k)) (PreH16 : (k <= arr_size)) (PreH17 : (out_size <= k)) (PreH18 : (i = (arr_size - k ))) (PreH19 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (seven_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_46 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l)))) (PreH13 : (arr_size = (Zlength (sorted_full_l)))) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (eight_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_47 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l)))) (PreH13 : (arr_size = (Zlength (sorted_full_l)))) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size = (Zlength (ptrs)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs) ((cons (nine_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_48 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) < 1)) (PreH2 : (k < arr_size)) (PreH3 : (arr_size = (Zlength (sorted_l)))) (PreH4 : (arr_size = (Zlength (sorted_full_l)))) (PreH5 : (sorted_int_list_by 1 sorted_l )) (PreH6 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH7 : (0 <= k)) (PreH8 : (k <= arr_size)) (PreH9 : (out_size <= k)) (PreH10 : (i = (arr_size - k ))) (PreH11 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH12 : (out_size = (Zlength (rows)))) (PreH13 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_49 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) > 9)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH3 : (k < arr_size)) (PreH4 : (arr_size = (Zlength (sorted_l)))) (PreH5 : (arr_size = (Zlength (sorted_full_l)))) (PreH6 : (sorted_int_list_by 1 sorted_l )) (PreH7 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH8 : (0 <= k)) (PreH9 : (k <= arr_size)) (PreH10 : (out_size <= k)) (PreH11 : (i = (arr_size - k ))) (PreH12 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH13 : (out_size = (Zlength (rows)))) (PreH14 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> ((arr_size - 1 ) - k ))
  **  ((( &( "d" ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_entail_wit_1 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) ,
  (IntArray.undef_full retval_3 arr_size_pre )
  **  (PtrArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  EX (copied_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (copied_l = (sublist (0) (0) (input_l))) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg retval_3 0 0 copied_l )
  **  (IntArray.undef_seg retval_3 0 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full retval_2 arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) ,
  (PtrArray.undef_full retval_2 arr_size_pre )
  **  (GlobalStrings LitMap )
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
|--
  “ ((@nil Z) = (sublist (0) (0) (input_l))) ”
  &&  (PtrArray.undef_full retval_2 arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_1_split_goal_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) ,
  (PtrArray.undef_full retval_2 arr_size_pre )
  **  (GlobalStrings LitMap )
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
|--
  “ ((@nil Z) = (sublist (0) (0) (input_l))) ”
.

Definition by_length_entail_wit_1_split_goal_spatial := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (arr_pre <> 0)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) ,
  (PtrArray.undef_full retval_2 arr_size_pre )
  **  (GlobalStrings LitMap )
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
|--
  (PtrArray.undef_full retval_2 arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_2 := 
(
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l_2: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i < arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l_2 = (sublist (0) (i) (input_l)))) ,
  (IntArray.seg tmp 0 (i + 1 ) (app (copied_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size )
  **  (IntArray.full arr arr_size input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (copied_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (copied_l = (sublist (0) ((i + 1 )) (input_l))) ”
  &&  (IntArray.full arr arr_size input_l )
  **  (IntArray.seg tmp 0 (i + 1 ) copied_l )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (input_l: (@list Z)) (data: Z) (copied_l_2: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i < arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l_2 = (sublist (0) (i) (input_l)))) ,
  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((app (copied_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) (input_l))) ”
  &&  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_2_split_goal_1 := 
forall (input_l: (@list Z)) (data: Z) (copied_l_2: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i < arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l_2 = (sublist (0) (i) (input_l)))) ,
  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((app (copied_l_2) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) (input_l))) ”
.

Definition by_length_entail_wit_2_split_goal_spatial := 
forall (input_l: (@list Z)) (data: Z) (copied_l_2: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i < arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l_2 = (sublist (0) (i) (input_l)))) ,
  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_3 := 
(
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size = (Zlength (sorted_l_2)))) (PreH2 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH3 : (0 <= arr_size)) (PreH4 : (arr_size < INT_MAX)) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH6 : (sorted_int_list_by 1 sorted_l_2 )) (PreH7 : (i >= arr_size)) (PreH8 : (0 <= i)) (PreH9 : (i <= arr_size)) (PreH10 : (arr_size = (Zlength (input_l)))) (PreH11 : (0 <= arr_size)) (PreH12 : (arr_size < INT_MAX)) (PreH13 : (copied_l = (sublist (0) (i) (input_l)))) ,
  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  (IntArray.full arr arr_size input_l )
  **  (IntArray.seg tmp 0 i copied_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (nine_val: Z)  (eight_val: Z)  (seven_val: Z)  (six_val: Z)  (five_val: Z)  (four_val: Z)  (three_val: Z)  (two_val: Z)  (one_val: Z)  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (out_size <= 0) ” 
  &&  “ (i = (arr_size - 0 )) ” 
  &&  “ (output_state_105 LitMap sorted_l 0 rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (tmp: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size = (Zlength (sorted_l_2)))) (PreH2 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH3 : (0 <= arr_size)) (PreH4 : (arr_size < INT_MAX)) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH6 : (sorted_int_list_by 1 sorted_l_2 )) (PreH7 : (i >= arr_size)) (PreH8 : (0 <= i)) (PreH9 : (i <= arr_size)) (PreH10 : (arr_size = (Zlength (input_l)))) (PreH11 : (0 <= arr_size)) (PreH12 : (arr_size < INT_MAX)) (PreH13 : (copied_l = (sublist (0) (i) (input_l)))) ,
  (IntArray.seg tmp 0 i copied_l )
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (nine_val: Z)  (eight_val: Z)  (seven_val: Z)  (six_val: Z)  (five_val: Z)  (four_val: Z)  (three_val: Z)  (two_val: Z)  (one_val: Z) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (out_size <= 0) ” 
  &&  “ (i = (arr_size - 0 )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) 0 rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_1 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 1)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH4 : (k < arr_size)) (PreH5 : (arr_size = (Zlength (sorted_l_2)))) (PreH6 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH7 : (sorted_int_list_by 1 sorted_l_2 )) (PreH8 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size)) (PreH11 : (out_size <= k)) (PreH12 : (i = (arr_size - k ))) (PreH13 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH14 : (out_size = (Zlength (rows_2)))) (PreH15 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (one_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (one_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 1)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH4 : (k < arr_size)) (PreH5 : (arr_size = (Zlength (sorted_l_2)))) (PreH6 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH7 : (sorted_int_list_by 1 sorted_l_2 )) (PreH8 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size)) (PreH11 : (out_size <= k)) (PreH12 : (i = (arr_size - k ))) (PreH13 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH14 : (out_size = (Zlength (rows_2)))) (PreH15 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (one_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (one_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_2 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (two_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 2)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH5 : (k < arr_size)) (PreH6 : (arr_size = (Zlength (sorted_l_2)))) (PreH7 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH10 : (0 <= k)) (PreH11 : (k <= arr_size)) (PreH12 : (out_size <= k)) (PreH13 : (i = (arr_size - k ))) (PreH14 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH15 : (out_size = (Zlength (rows_2)))) (PreH16 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (two_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (two_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 2)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH5 : (k < arr_size)) (PreH6 : (arr_size = (Zlength (sorted_l_2)))) (PreH7 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH10 : (0 <= k)) (PreH11 : (k <= arr_size)) (PreH12 : (out_size <= k)) (PreH13 : (i = (arr_size - k ))) (PreH14 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH15 : (out_size = (Zlength (rows_2)))) (PreH16 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (two_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (two_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_3 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (three_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 3)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH6 : (k < arr_size)) (PreH7 : (arr_size = (Zlength (sorted_l_2)))) (PreH8 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH9 : (sorted_int_list_by 1 sorted_l_2 )) (PreH10 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH11 : (0 <= k)) (PreH12 : (k <= arr_size)) (PreH13 : (out_size <= k)) (PreH14 : (i = (arr_size - k ))) (PreH15 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH16 : (out_size = (Zlength (rows_2)))) (PreH17 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (three_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (three_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 3)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH6 : (k < arr_size)) (PreH7 : (arr_size = (Zlength (sorted_l_2)))) (PreH8 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH9 : (sorted_int_list_by 1 sorted_l_2 )) (PreH10 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH11 : (0 <= k)) (PreH12 : (k <= arr_size)) (PreH13 : (out_size <= k)) (PreH14 : (i = (arr_size - k ))) (PreH15 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH16 : (out_size = (Zlength (rows_2)))) (PreH17 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (three_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (three_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_4 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (four_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 4)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH7 : (k < arr_size)) (PreH8 : (arr_size = (Zlength (sorted_l_2)))) (PreH9 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH10 : (sorted_int_list_by 1 sorted_l_2 )) (PreH11 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (0 <= k)) (PreH13 : (k <= arr_size)) (PreH14 : (out_size <= k)) (PreH15 : (i = (arr_size - k ))) (PreH16 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (four_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (four_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 4)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH7 : (k < arr_size)) (PreH8 : (arr_size = (Zlength (sorted_l_2)))) (PreH9 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH10 : (sorted_int_list_by 1 sorted_l_2 )) (PreH11 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH12 : (0 <= k)) (PreH13 : (k <= arr_size)) (PreH14 : (out_size <= k)) (PreH15 : (i = (arr_size - k ))) (PreH16 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH17 : (out_size = (Zlength (rows_2)))) (PreH18 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (four_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (four_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_5 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (five_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 5)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH8 : (k < arr_size)) (PreH9 : (arr_size = (Zlength (sorted_l_2)))) (PreH10 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH11 : (sorted_int_list_by 1 sorted_l_2 )) (PreH12 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH13 : (0 <= k)) (PreH14 : (k <= arr_size)) (PreH15 : (out_size <= k)) (PreH16 : (i = (arr_size - k ))) (PreH17 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (five_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (five_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 5)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH8 : (k < arr_size)) (PreH9 : (arr_size = (Zlength (sorted_l_2)))) (PreH10 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH11 : (sorted_int_list_by 1 sorted_l_2 )) (PreH12 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH13 : (0 <= k)) (PreH14 : (k <= arr_size)) (PreH15 : (out_size <= k)) (PreH16 : (i = (arr_size - k ))) (PreH17 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH18 : (out_size = (Zlength (rows_2)))) (PreH19 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (five_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (five_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_6 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (six_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 6)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 5)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH9 : (k < arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l_2)))) (PreH11 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (six_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (six_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 6)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 5)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH9 : (k < arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l_2)))) (PreH11 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH12 : (sorted_int_list_by 1 sorted_l_2 )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH19 : (out_size = (Zlength (rows_2)))) (PreH20 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (six_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (six_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_7 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (seven_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 7)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 6)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 5)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH10 : (k < arr_size)) (PreH11 : (arr_size = (Zlength (sorted_l_2)))) (PreH12 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH15 : (0 <= k)) (PreH16 : (k <= arr_size)) (PreH17 : (out_size <= k)) (PreH18 : (i = (arr_size - k ))) (PreH19 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH20 : (out_size = (Zlength (rows_2)))) (PreH21 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (seven_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (seven_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 7)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 6)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 5)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH10 : (k < arr_size)) (PreH11 : (arr_size = (Zlength (sorted_l_2)))) (PreH12 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH13 : (sorted_int_list_by 1 sorted_l_2 )) (PreH14 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH15 : (0 <= k)) (PreH16 : (k <= arr_size)) (PreH17 : (out_size <= k)) (PreH18 : (i = (arr_size - k ))) (PreH19 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH20 : (out_size = (Zlength (rows_2)))) (PreH21 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (seven_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (seven_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_8 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (eight_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l_2)))) (PreH13 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH14 : (sorted_int_list_by 1 sorted_l_2 )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (eight_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (eight_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) = 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l_2)))) (PreH13 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH14 : (sorted_int_list_by 1 sorted_l_2 )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (eight_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (eight_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_9 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (nine_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l_2)))) (PreH13 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH14 : (sorted_int_list_by 1 sorted_l_2 )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size = (Zlength (ptrs_2)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (ptrs_2) ((cons (nine_val) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr arr_size input_l )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (nine_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l_2)))) (PreH13 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH14 : (sorted_int_list_by 1 sorted_l_2 )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH21 : (out_size = (Zlength (rows_2)))) (PreH22 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows (app (ptrs_2) ((cons (nine_val) ((@nil Z))))) ) ” 
  &&  “ ((out_size + 1 ) = (Zlength (rows))) ” 
  &&  “ ((out_size + 1 ) = (Zlength ((app (ptrs_2) ((cons (nine_val) ((@nil Z)))))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_10 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) < 1)) (PreH2 : (k < arr_size)) (PreH3 : (arr_size = (Zlength (sorted_l_2)))) (PreH4 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH5 : (sorted_int_list_by 1 sorted_l_2 )) (PreH6 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH7 : (0 <= k)) (PreH8 : (k <= arr_size)) (PreH9 : (out_size <= k)) (PreH10 : (i = (arr_size - k ))) (PreH11 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH12 : (out_size = (Zlength (rows_2)))) (PreH13 : (out_size = (Zlength (ptrs_2)))) ,
  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ (out_size <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) < 1)) (PreH2 : (k < arr_size)) (PreH3 : (arr_size = (Zlength (sorted_l_2)))) (PreH4 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH5 : (sorted_int_list_by 1 sorted_l_2 )) (PreH6 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH7 : (0 <= k)) (PreH8 : (k <= arr_size)) (PreH9 : (out_size <= k)) (PreH10 : (i = (arr_size - k ))) (PreH11 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH12 : (out_size = (Zlength (rows_2)))) (PreH13 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ (out_size <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows ptrs_2 ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs_2))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_11 := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) > 9)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH3 : (k < arr_size)) (PreH4 : (arr_size = (Zlength (sorted_l_2)))) (PreH5 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH6 : (sorted_int_list_by 1 sorted_l_2 )) (PreH7 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH8 : (0 <= k)) (PreH9 : (k <= arr_size)) (PreH10 : (out_size <= k)) (PreH11 : (i = (arr_size - k ))) (PreH12 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH13 : (out_size = (Zlength (rows_2)))) (PreH14 : (out_size = (Zlength (ptrs_2)))) ,
  (IntArray.full tmp arr_size sorted_full_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs_2 )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z)))  (ptrs: (@list Z))  (sorted_full_l: (@list Z))  (sorted_l: (@list Z)) ,
  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ (out_size <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap sorted_l (k + 1 ) rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (rows_2: (@list (@list Z))) (ptrs_2: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l_2: (@list Z)) (sorted_l_2: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) > 9)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l_2 0) >= 1)) (PreH3 : (k < arr_size)) (PreH4 : (arr_size = (Zlength (sorted_l_2)))) (PreH5 : (arr_size = (Zlength (sorted_full_l_2)))) (PreH6 : (sorted_int_list_by 1 sorted_l_2 )) (PreH7 : ((sublist (0) (arr_size) (sorted_full_l_2)) = sorted_l_2)) (PreH8 : (0 <= k)) (PreH9 : (k <= arr_size)) (PreH10 : (out_size <= k)) (PreH11 : (i = (arr_size - k ))) (PreH12 : (output_state_105 LitMap sorted_l_2 k rows_2 ptrs_2 )) (PreH13 : (out_size = (Zlength (rows_2)))) (PreH14 : (out_size = (Zlength (ptrs_2)))) ,
  (digit_literals_heap_105 LitMap )
|--
  EX (rows: (@list (@list Z))) ,
  “ (arr_size = (Zlength ((sublist (0) (arr_size) (sorted_full_l_2))))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l_2))) ” 
  &&  “ (sorted_int_list_by 1 (sublist (0) (arr_size) (sorted_full_l_2)) ) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size) ” 
  &&  “ (out_size <= (k + 1 )) ” 
  &&  “ (((arr_size - 1 ) - k ) = (arr_size - (k + 1 ) )) ” 
  &&  “ (output_state_105 LitMap (sublist (0) (arr_size) (sorted_full_l_2)) (k + 1 ) rows ptrs_2 ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs_2))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_return_wit_1 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (arr: Z) (data_2: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k >= arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data_2 0 out_size ptrs )
  **  (PtrArray.undef_seg data_2 out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= arr_size_pre) ” 
  &&  “ (output_size = (Zlength (output_rows))) ” 
  &&  “ (output_size = (Zlength (output_ptrs))) ” 
  &&  “ (problem_105_spec_z input_l output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (PtrArray.seg data 0 output_size output_ptrs )
  **  (PtrArray.undef_seg data output_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (arr: Z) (data_2: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k >= arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data_2 0 out_size ptrs )
  **  (PtrArray.undef_seg data_2 out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (0 <= (Zlength (output_rows))) ” 
  &&  “ ((Zlength (output_rows)) <= arr_size_pre) ” 
  &&  “ ((Zlength (output_rows)) = (Zlength (output_ptrs))) ” 
  &&  “ (problem_105_spec_z input_l output_rows ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
  **  (PtrArray.undef_seg data_2 (Zlength (output_rows)) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
).

Definition by_length_partial_solve_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (PreH1 : (arr_pre <> 0)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) ,
  (store_stringLit (LitMap (("Nine"%string))) ("Nine"%string) )
  **  (store_stringLit (LitMap (("Eight"%string))) ("Eight"%string) )
  **  (store_stringLit (LitMap (("Seven"%string))) ("Seven"%string) )
  **  (store_stringLit (LitMap (("Six"%string))) ("Six"%string) )
  **  (store_stringLit (LitMap (("Five"%string))) ("Five"%string) )
  **  (store_stringLit (LitMap (("Four"%string))) ("Four"%string) )
  **  (store_stringLit (LitMap (("Three"%string))) ("Three"%string) )
  **  (store_stringLit (LitMap (("Two"%string))) ("Two"%string) )
  **  (store_stringLit (LitMap (("One"%string))) ("One"%string) )
  **  (GlobalStrings_missing LitMap (cons (("One"%string)) ((@nil string))) )
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ”
  &&  (GlobalStrings LitMap )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition by_length_partial_solve_wit_2_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (arr_pre <> 0)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition by_length_partial_solve_wit_2_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (arr_pre <> 0)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition by_length_partial_solve_wit_2 := by_length_partial_solve_wit_2_pure -> by_length_partial_solve_wit_2_aux.

Definition by_length_partial_solve_wit_3_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) ,
  ((( &( "tmp" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nine" ) )) # Ptr  |-> ((LitMap (("Nine"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "eight" ) )) # Ptr  |-> ((LitMap (("Eight"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "seven" ) )) # Ptr  |-> ((LitMap (("Seven"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "six" ) )) # Ptr  |-> ((LitMap (("Six"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "five" ) )) # Ptr  |-> ((LitMap (("Five"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "four" ) )) # Ptr  |-> ((LitMap (("Four"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "three" ) )) # Ptr  |-> ((LitMap (("Three"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "two" ) )) # Ptr  |-> ((LitMap (("Two"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "one" ) )) # Ptr  |-> ((LitMap (("One"%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition by_length_partial_solve_wit_3_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (arr_pre <> 0)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) ,
  (PtrArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (arr_size_pre >= 0) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (arr_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ”
  &&  (PtrArray.undef_full retval_2 arr_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (GlobalStrings LitMap )
  **  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition by_length_partial_solve_wit_3 := by_length_partial_solve_wit_3_pure -> by_length_partial_solve_wit_3_aux.

Definition by_length_partial_solve_wit_4 := 
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i < arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l = (sublist (0) (i) (input_l)))) ,
  (IntArray.full arr arr_size input_l )
  **  (IntArray.seg tmp 0 i copied_l )
  **  (IntArray.undef_seg tmp i arr_size )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (copied_l = (sublist (0) (i) (input_l))) ”
  &&  (((arr + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr i 0 arr_size input_l )
  **  (IntArray.seg tmp 0 i copied_l )
  **  (IntArray.undef_seg tmp i arr_size )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_5 := 
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i < arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l = (sublist (0) (i) (input_l)))) ,
  (IntArray.full arr arr_size input_l )
  **  (IntArray.seg tmp 0 i copied_l )
  **  (IntArray.undef_seg tmp i arr_size )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (i < arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (copied_l = (sublist (0) (i) (input_l))) ”
  &&  (((tmp + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size )
  **  (IntArray.full arr arr_size input_l )
  **  (IntArray.seg tmp 0 i copied_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_6_pure := 
(
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i >= arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l = (sublist (0) (i) (input_l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.seg tmp 0 i copied_l )
  **  (IntArray.undef_seg tmp i arr_size )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= arr_size) ” 
  &&  “ (arr_size <= arr_size) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (tmp <> 0) ”
) \/
(
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (out_size <= INT_MAX)) (PreH2 : (arr_size <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (out_size >= INT_MIN)) (PreH5 : (arr_size >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (i >= arr_size)) (PreH8 : (0 <= i)) (PreH9 : (i <= arr_size)) (PreH10 : (arr_size = (Zlength (input_l)))) (PreH11 : (0 <= arr_size)) (PreH12 : (arr_size < INT_MAX)) (PreH13 : (copied_l = (sublist (0) (i) (input_l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.seg tmp 0 i copied_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (tmp <> 0) ”
).

Definition by_length_partial_solve_wit_6_pure_split_goal_1 := 
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (out_size <= INT_MAX)) (PreH2 : (arr_size <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (out_size >= INT_MIN)) (PreH5 : (arr_size >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (i >= arr_size)) (PreH8 : (0 <= i)) (PreH9 : (i <= arr_size)) (PreH10 : (arr_size = (Zlength (input_l)))) (PreH11 : (0 <= arr_size)) (PreH12 : (arr_size < INT_MAX)) (PreH13 : (copied_l = (sublist (0) (i) (input_l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.seg tmp 0 i copied_l )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (tmp <> 0) ”
.

Definition by_length_partial_solve_wit_6_aux := 
forall (input_l: (@list Z)) (out_size: Z) (data: Z) (out: Z) (tmp: Z) (arr: Z) (copied_l: (@list Z)) (arr_size: Z) (i: Z) (PreH1 : (i >= arr_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= arr_size)) (PreH4 : (arr_size = (Zlength (input_l)))) (PreH5 : (0 <= arr_size)) (PreH6 : (arr_size < INT_MAX)) (PreH7 : (copied_l = (sublist (0) (i) (input_l)))) ,
  (IntArray.full arr arr_size input_l )
  **  (IntArray.seg tmp 0 i copied_l )
  **  (IntArray.undef_seg tmp i arr_size )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= arr_size) ” 
  &&  “ (arr_size <= arr_size) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (i >= arr_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size) ” 
  &&  “ (arr_size = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (copied_l = (sublist (0) (i) (input_l))) ”
  &&  (IntArray.undef_seg tmp arr_size arr_size )
  **  (IntArray.full arr arr_size input_l )
  **  (IntArray.seg tmp 0 i copied_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (PtrArray.undef_full data arr_size )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_6 := by_length_partial_solve_wit_6_pure -> by_length_partial_solve_wit_6_aux.

Definition by_length_partial_solve_wit_7 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k < arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((tmp + (((arr_size - 1 ) - k ) * sizeof(INT) ) )) # Int  |-> (Znth ((arr_size - 1 ) - k ) sorted_full_l 0))
  **  (IntArray.missing_i tmp ((arr_size - 1 ) - k ) 0 arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_8 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 1)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH4 : (k < arr_size)) (PreH5 : (arr_size = (Zlength (sorted_l)))) (PreH6 : (arr_size = (Zlength (sorted_full_l)))) (PreH7 : (sorted_int_list_by 1 sorted_l )) (PreH8 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size)) (PreH11 : (out_size <= k)) (PreH12 : (i = (arr_size - k ))) (PreH13 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH14 : (out_size = (Zlength (rows)))) (PreH15 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_9 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 2)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH5 : (k < arr_size)) (PreH6 : (arr_size = (Zlength (sorted_l)))) (PreH7 : (arr_size = (Zlength (sorted_full_l)))) (PreH8 : (sorted_int_list_by 1 sorted_l )) (PreH9 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH10 : (0 <= k)) (PreH11 : (k <= arr_size)) (PreH12 : (out_size <= k)) (PreH13 : (i = (arr_size - k ))) (PreH14 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH15 : (out_size = (Zlength (rows)))) (PreH16 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 2) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_10 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 3)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH6 : (k < arr_size)) (PreH7 : (arr_size = (Zlength (sorted_l)))) (PreH8 : (arr_size = (Zlength (sorted_full_l)))) (PreH9 : (sorted_int_list_by 1 sorted_l )) (PreH10 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH11 : (0 <= k)) (PreH12 : (k <= arr_size)) (PreH13 : (out_size <= k)) (PreH14 : (i = (arr_size - k ))) (PreH15 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH16 : (out_size = (Zlength (rows)))) (PreH17 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 3) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_11 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 4)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH7 : (k < arr_size)) (PreH8 : (arr_size = (Zlength (sorted_l)))) (PreH9 : (arr_size = (Zlength (sorted_full_l)))) (PreH10 : (sorted_int_list_by 1 sorted_l )) (PreH11 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH12 : (0 <= k)) (PreH13 : (k <= arr_size)) (PreH14 : (out_size <= k)) (PreH15 : (i = (arr_size - k ))) (PreH16 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH17 : (out_size = (Zlength (rows)))) (PreH18 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 4) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_12 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 5)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH8 : (k < arr_size)) (PreH9 : (arr_size = (Zlength (sorted_l)))) (PreH10 : (arr_size = (Zlength (sorted_full_l)))) (PreH11 : (sorted_int_list_by 1 sorted_l )) (PreH12 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH13 : (0 <= k)) (PreH14 : (k <= arr_size)) (PreH15 : (out_size <= k)) (PreH16 : (i = (arr_size - k ))) (PreH17 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH18 : (out_size = (Zlength (rows)))) (PreH19 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 5) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_13 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 6)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH9 : (k < arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l)))) (PreH11 : (arr_size = (Zlength (sorted_full_l)))) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 6) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_14 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 7)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH10 : (k < arr_size)) (PreH11 : (arr_size = (Zlength (sorted_l)))) (PreH12 : (arr_size = (Zlength (sorted_full_l)))) (PreH13 : (sorted_int_list_by 1 sorted_l )) (PreH14 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH15 : (0 <= k)) (PreH16 : (k <= arr_size)) (PreH17 : (out_size <= k)) (PreH18 : (i = (arr_size - k ))) (PreH19 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH20 : (out_size = (Zlength (rows)))) (PreH21 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 7) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_15 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l)))) (PreH13 : (arr_size = (Zlength (sorted_full_l)))) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) = 8) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_16 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 8)) (PreH2 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7)) (PreH3 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6)) (PreH4 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5)) (PreH5 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4)) (PreH6 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3)) (PreH7 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2)) (PreH8 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1)) (PreH9 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9)) (PreH10 : ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1)) (PreH11 : (k < arr_size)) (PreH12 : (arr_size = (Zlength (sorted_l)))) (PreH13 : (arr_size = (Zlength (sorted_full_l)))) (PreH14 : (sorted_int_list_by 1 sorted_l )) (PreH15 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH16 : (0 <= k)) (PreH17 : (k <= arr_size)) (PreH18 : (out_size <= k)) (PreH19 : (i = (arr_size - k ))) (PreH20 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH21 : (out_size = (Zlength (rows)))) (PreH22 : (out_size = (Zlength (ptrs)))) ,
  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 8) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 7) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 6) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 5) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 4) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 3) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 2) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <> 1) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) <= 9) ” 
  &&  “ ((Znth ((arr_size - 1 ) - k ) sorted_full_l 0) >= 1) ” 
  &&  “ (k < arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size )
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_17_pure := 
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (d_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k >= arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d_val)
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (tmp <> 0) ”
) \/
(
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (d_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (d_val <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (arr_size <= INT_MAX)) (PreH5 : (d_val >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (out_size >= INT_MIN)) (PreH8 : (arr_size >= INT_MIN)) (PreH9 : (k >= arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l)))) (PreH11 : (arr_size = (Zlength (sorted_full_l)))) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size = (Zlength (ptrs)))) ,
  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d_val)
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (tmp <> 0) ” 
  &&  “ (arr_size < INT_MAX) ”
).

Definition by_length_partial_solve_wit_17_pure_split_goal_1 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (d_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (d_val <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (arr_size <= INT_MAX)) (PreH5 : (d_val >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (out_size >= INT_MIN)) (PreH8 : (arr_size >= INT_MIN)) (PreH9 : (k >= arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l)))) (PreH11 : (arr_size = (Zlength (sorted_full_l)))) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size = (Zlength (ptrs)))) ,
  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d_val)
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (tmp <> 0) ”
.

Definition by_length_partial_solve_wit_17_pure_split_goal_2 := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (nine_val: Z) (eight_val: Z) (seven_val: Z) (six_val: Z) (five_val: Z) (four_val: Z) (three_val: Z) (two_val: Z) (one_val: Z) (d_val: Z) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (d_val <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (out_size <= INT_MAX)) (PreH4 : (arr_size <= INT_MAX)) (PreH5 : (d_val >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (out_size >= INT_MIN)) (PreH8 : (arr_size >= INT_MIN)) (PreH9 : (k >= arr_size)) (PreH10 : (arr_size = (Zlength (sorted_l)))) (PreH11 : (arr_size = (Zlength (sorted_full_l)))) (PreH12 : (sorted_int_list_by 1 sorted_l )) (PreH13 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH14 : (0 <= k)) (PreH15 : (k <= arr_size)) (PreH16 : (out_size <= k)) (PreH17 : (i = (arr_size - k ))) (PreH18 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH19 : (out_size = (Zlength (rows)))) (PreH20 : (out_size = (Zlength (ptrs)))) ,
  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d_val)
  **  ((( &( "one" ) )) # Ptr  |-> one_val)
  **  ((( &( "two" ) )) # Ptr  |-> two_val)
  **  ((( &( "three" ) )) # Ptr  |-> three_val)
  **  ((( &( "four" ) )) # Ptr  |-> four_val)
  **  ((( &( "five" ) )) # Ptr  |-> five_val)
  **  ((( &( "six" ) )) # Ptr  |-> six_val)
  **  ((( &( "seven" ) )) # Ptr  |-> seven_val)
  **  ((( &( "eight" ) )) # Ptr  |-> eight_val)
  **  ((( &( "nine" ) )) # Ptr  |-> nine_val)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (arr_size < INT_MAX) ”
.

Definition by_length_partial_solve_wit_17_aux := 
forall (input_l: (@list Z)) (arr: Z) (tmp: Z) (data: Z) (out: Z) (rows: (@list (@list Z))) (ptrs: (@list Z)) (i: Z) (out_size: Z) (k: Z) (sorted_full_l: (@list Z)) (sorted_l: (@list Z)) (arr_size: Z) (PreH1 : (k >= arr_size)) (PreH2 : (arr_size = (Zlength (sorted_l)))) (PreH3 : (arr_size = (Zlength (sorted_full_l)))) (PreH4 : (sorted_int_list_by 1 sorted_l )) (PreH5 : ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l)) (PreH6 : (0 <= k)) (PreH7 : (k <= arr_size)) (PreH8 : (out_size <= k)) (PreH9 : (i = (arr_size - k ))) (PreH10 : (output_state_105 LitMap sorted_l k rows ptrs )) (PreH11 : (out_size = (Zlength (rows)))) (PreH12 : (out_size = (Zlength (ptrs)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full tmp arr_size sorted_full_l )
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (arr_size < INT_MAX) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (k >= arr_size) ” 
  &&  “ (arr_size = (Zlength (sorted_l))) ” 
  &&  “ (arr_size = (Zlength (sorted_full_l))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ ((sublist (0) (arr_size) (sorted_full_l)) = sorted_l) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (i = (arr_size - k )) ” 
  &&  “ (output_state_105 LitMap sorted_l k rows ptrs ) ” 
  &&  “ (out_size = (Zlength (rows))) ” 
  &&  “ (out_size = (Zlength (ptrs))) ”
  &&  (IntArray.full tmp arr_size sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr arr_size input_l )
  **  (PtrArray.seg data 0 out_size ptrs )
  **  (PtrArray.undef_seg data out_size arr_size )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_17 := by_length_partial_solve_wit_17_pure -> by_length_partial_solve_wit_17_aux.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include ptr_array_seg_Strategy_Correct.
Include char_array_Strategy_Correct.
Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_by_length_safety_wit_1 : by_length_safety_wit_1.
Axiom proof_of_by_length_safety_wit_2 : by_length_safety_wit_2.
Axiom proof_of_by_length_safety_wit_3 : by_length_safety_wit_3.
Axiom proof_of_by_length_safety_wit_4 : by_length_safety_wit_4.
Axiom proof_of_by_length_safety_wit_5 : by_length_safety_wit_5.
Axiom proof_of_by_length_safety_wit_6 : by_length_safety_wit_6.
Axiom proof_of_by_length_safety_wit_7 : by_length_safety_wit_7.
Axiom proof_of_by_length_safety_wit_8 : by_length_safety_wit_8.
Axiom proof_of_by_length_safety_wit_9 : by_length_safety_wit_9.
Axiom proof_of_by_length_safety_wit_10 : by_length_safety_wit_10.
Axiom proof_of_by_length_safety_wit_11 : by_length_safety_wit_11.
Axiom proof_of_by_length_safety_wit_12 : by_length_safety_wit_12.
Axiom proof_of_by_length_safety_wit_13 : by_length_safety_wit_13.
Axiom proof_of_by_length_safety_wit_14 : by_length_safety_wit_14.
Axiom proof_of_by_length_safety_wit_15 : by_length_safety_wit_15.
Axiom proof_of_by_length_safety_wit_16 : by_length_safety_wit_16.
Axiom proof_of_by_length_safety_wit_17 : by_length_safety_wit_17.
Axiom proof_of_by_length_safety_wit_18 : by_length_safety_wit_18.
Axiom proof_of_by_length_safety_wit_19 : by_length_safety_wit_19.
Axiom proof_of_by_length_safety_wit_20 : by_length_safety_wit_20.
Axiom proof_of_by_length_safety_wit_21 : by_length_safety_wit_21.
Axiom proof_of_by_length_safety_wit_22 : by_length_safety_wit_22.
Axiom proof_of_by_length_safety_wit_23 : by_length_safety_wit_23.
Axiom proof_of_by_length_safety_wit_24 : by_length_safety_wit_24.
Axiom proof_of_by_length_safety_wit_25 : by_length_safety_wit_25.
Axiom proof_of_by_length_safety_wit_26 : by_length_safety_wit_26.
Axiom proof_of_by_length_safety_wit_27 : by_length_safety_wit_27.
Axiom proof_of_by_length_safety_wit_28 : by_length_safety_wit_28.
Axiom proof_of_by_length_safety_wit_29 : by_length_safety_wit_29.
Axiom proof_of_by_length_safety_wit_30 : by_length_safety_wit_30.
Axiom proof_of_by_length_safety_wit_31 : by_length_safety_wit_31.
Axiom proof_of_by_length_safety_wit_32 : by_length_safety_wit_32.
Axiom proof_of_by_length_safety_wit_33 : by_length_safety_wit_33.
Axiom proof_of_by_length_safety_wit_34 : by_length_safety_wit_34.
Axiom proof_of_by_length_safety_wit_35 : by_length_safety_wit_35.
Axiom proof_of_by_length_safety_wit_36 : by_length_safety_wit_36.
Axiom proof_of_by_length_safety_wit_37 : by_length_safety_wit_37.
Axiom proof_of_by_length_safety_wit_38 : by_length_safety_wit_38.
Axiom proof_of_by_length_safety_wit_39 : by_length_safety_wit_39.
Axiom proof_of_by_length_safety_wit_40 : by_length_safety_wit_40.
Axiom proof_of_by_length_safety_wit_41 : by_length_safety_wit_41.
Axiom proof_of_by_length_safety_wit_42 : by_length_safety_wit_42.
Axiom proof_of_by_length_safety_wit_43 : by_length_safety_wit_43.
Axiom proof_of_by_length_safety_wit_44 : by_length_safety_wit_44.
Axiom proof_of_by_length_safety_wit_45 : by_length_safety_wit_45.
Axiom proof_of_by_length_safety_wit_46 : by_length_safety_wit_46.
Axiom proof_of_by_length_safety_wit_47 : by_length_safety_wit_47.
Axiom proof_of_by_length_safety_wit_48 : by_length_safety_wit_48.
Axiom proof_of_by_length_safety_wit_49 : by_length_safety_wit_49.
Axiom proof_of_by_length_entail_wit_1 : by_length_entail_wit_1.
Axiom proof_of_by_length_entail_wit_2 : by_length_entail_wit_2.
Axiom proof_of_by_length_entail_wit_3 : by_length_entail_wit_3.
Axiom proof_of_by_length_entail_wit_4_1 : by_length_entail_wit_4_1.
Axiom proof_of_by_length_entail_wit_4_2 : by_length_entail_wit_4_2.
Axiom proof_of_by_length_entail_wit_4_3 : by_length_entail_wit_4_3.
Axiom proof_of_by_length_entail_wit_4_4 : by_length_entail_wit_4_4.
Axiom proof_of_by_length_entail_wit_4_5 : by_length_entail_wit_4_5.
Axiom proof_of_by_length_entail_wit_4_6 : by_length_entail_wit_4_6.
Axiom proof_of_by_length_entail_wit_4_7 : by_length_entail_wit_4_7.
Axiom proof_of_by_length_entail_wit_4_8 : by_length_entail_wit_4_8.
Axiom proof_of_by_length_entail_wit_4_9 : by_length_entail_wit_4_9.
Axiom proof_of_by_length_entail_wit_4_10 : by_length_entail_wit_4_10.
Axiom proof_of_by_length_entail_wit_4_11 : by_length_entail_wit_4_11.
Axiom proof_of_by_length_return_wit_1 : by_length_return_wit_1.
Axiom proof_of_by_length_partial_solve_wit_1 : by_length_partial_solve_wit_1.
Axiom proof_of_by_length_partial_solve_wit_2_pure : by_length_partial_solve_wit_2_pure.
Axiom proof_of_by_length_partial_solve_wit_2 : by_length_partial_solve_wit_2.
Axiom proof_of_by_length_partial_solve_wit_3_pure : by_length_partial_solve_wit_3_pure.
Axiom proof_of_by_length_partial_solve_wit_3 : by_length_partial_solve_wit_3.
Axiom proof_of_by_length_partial_solve_wit_4 : by_length_partial_solve_wit_4.
Axiom proof_of_by_length_partial_solve_wit_5 : by_length_partial_solve_wit_5.
Axiom proof_of_by_length_partial_solve_wit_6_pure : by_length_partial_solve_wit_6_pure.
Axiom proof_of_by_length_partial_solve_wit_6 : by_length_partial_solve_wit_6.
Axiom proof_of_by_length_partial_solve_wit_7 : by_length_partial_solve_wit_7.
Axiom proof_of_by_length_partial_solve_wit_8 : by_length_partial_solve_wit_8.
Axiom proof_of_by_length_partial_solve_wit_9 : by_length_partial_solve_wit_9.
Axiom proof_of_by_length_partial_solve_wit_10 : by_length_partial_solve_wit_10.
Axiom proof_of_by_length_partial_solve_wit_11 : by_length_partial_solve_wit_11.
Axiom proof_of_by_length_partial_solve_wit_12 : by_length_partial_solve_wit_12.
Axiom proof_of_by_length_partial_solve_wit_13 : by_length_partial_solve_wit_13.
Axiom proof_of_by_length_partial_solve_wit_14 : by_length_partial_solve_wit_14.
Axiom proof_of_by_length_partial_solve_wit_15 : by_length_partial_solve_wit_15.
Axiom proof_of_by_length_partial_solve_wit_16 : by_length_partial_solve_wit_16.
Axiom proof_of_by_length_partial_solve_wit_17_pure : by_length_partial_solve_wit_17_pure.
Axiom proof_of_by_length_partial_solve_wit_17 : by_length_partial_solve_wit_17.

End VC_Correct.
