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
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (out_size = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= arr_size_pre)) ,
  (IntArray.seg tmp 0 (i + 1 ) (app ((copy_prefix_105 (input_l) (i))) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition by_length_safety_wit_14 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (PreH1 : (0 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (arr_size_pre = (Zlength (input_l)))) (PreH4 : (problem_105_pre_z input_l )) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (out_size = 0)) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition by_length_safety_wit_15 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (PreH1 : (0 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (arr_size_pre = (Zlength (input_l)))) (PreH4 : (problem_105_pre_z input_l )) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (out_size = 0)) (PreH9 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH10 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH11 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH12 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH13 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH14 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH15 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH16 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH17 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH18 : (sorted_int_list_by 1 sorted_l )) (PreH19 : (Permutation input_l sorted_l )) (PreH20 : (arr_size_pre = (Zlength (sorted_l)))) ,
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_16 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (PreH1 : (0 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (arr_size_pre = (Zlength (input_l)))) (PreH4 : (problem_105_pre_z input_l )) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (out_size = 0)) (PreH9 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH10 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH11 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH12 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH13 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH14 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH15 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH16 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH17 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH18 : (sorted_int_list_by 1 sorted_l )) (PreH19 : (Permutation input_l sorted_l )) (PreH20 : (arr_size_pre = (Zlength (sorted_l)))) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition by_length_safety_wit_17 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_ptrs: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (((arr_size_pre - 1 ) - k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((arr_size_pre - 1 ) - k )) ”
.

Definition by_length_safety_wit_18 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_ptrs: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((arr_size_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (arr_size_pre - 1 )) ”
.

Definition by_length_safety_wit_19 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_ptrs: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition by_length_safety_wit_20 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (0 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (arr_size_pre = (Zlength (input_l)))) (PreH4 : (problem_105_pre_z input_l )) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (0 <= k)) (PreH9 : (k < arr_size_pre)) (PreH10 : (i = ((arr_size_pre - 1 ) - k ))) (PreH11 : (0 <= i)) (PreH12 : (i < arr_size_pre)) (PreH13 : (d = (Znth (i) (sorted_l) (0)))) (PreH14 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH15 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH16 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH17 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH18 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH19 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH20 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH21 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH22 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH23 : (0 <= out_size)) (PreH24 : (out_size <= k)) (PreH25 : (out_size = (Zlength (output_rows)))) (PreH26 : (sorted_int_list_by 1 sorted_l )) (PreH27 : (Permutation input_l sorted_l )) (PreH28 : (arr_size_pre = (Zlength (sorted_l)))) (PreH29 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition by_length_safety_wit_21 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d >= 1)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k < arr_size_pre)) (PreH11 : (i = ((arr_size_pre - 1 ) - k ))) (PreH12 : (0 <= i)) (PreH13 : (i < arr_size_pre)) (PreH14 : (d = (Znth (i) (sorted_l) (0)))) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (9 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 9) ”
.

Definition by_length_safety_wit_22 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <= 9)) (PreH2 : (d >= 1)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (tmp <> 0)) (PreH10 : (0 <= k)) (PreH11 : (k < arr_size_pre)) (PreH12 : (i = ((arr_size_pre - 1 ) - k ))) (PreH13 : (0 <= i)) (PreH14 : (i < arr_size_pre)) (PreH15 : (d = (Znth (i) (sorted_l) (0)))) (PreH16 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH17 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH18 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH19 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH20 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH21 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH22 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH23 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH24 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= k)) (PreH27 : (out_size = (Zlength (output_rows)))) (PreH28 : (sorted_int_list_by 1 sorted_l )) (PreH29 : (Permutation input_l sorted_l )) (PreH30 : (arr_size_pre = (Zlength (sorted_l)))) (PreH31 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition by_length_safety_wit_23 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 1)) (PreH2 : (d <= 9)) (PreH3 : (d >= 1)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (0 <= k)) (PreH12 : (k < arr_size_pre)) (PreH13 : (i = ((arr_size_pre - 1 ) - k ))) (PreH14 : (0 <= i)) (PreH15 : (i < arr_size_pre)) (PreH16 : (d = (Znth (i) (sorted_l) (0)))) (PreH17 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH18 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH19 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH20 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH21 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH22 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH23 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH24 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH25 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= k)) (PreH28 : (out_size = (Zlength (output_rows)))) (PreH29 : (sorted_int_list_by 1 sorted_l )) (PreH30 : (Permutation input_l sorted_l )) (PreH31 : (arr_size_pre = (Zlength (sorted_l)))) (PreH32 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition by_length_safety_wit_24 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 2)) (PreH2 : (d <> 1)) (PreH3 : (d <= 9)) (PreH4 : (d >= 1)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (0 <= k)) (PreH13 : (k < arr_size_pre)) (PreH14 : (i = ((arr_size_pre - 1 ) - k ))) (PreH15 : (0 <= i)) (PreH16 : (i < arr_size_pre)) (PreH17 : (d = (Znth (i) (sorted_l) (0)))) (PreH18 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH19 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH20 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH21 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH22 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH23 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH24 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH25 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH26 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH27 : (0 <= out_size)) (PreH28 : (out_size <= k)) (PreH29 : (out_size = (Zlength (output_rows)))) (PreH30 : (sorted_int_list_by 1 sorted_l )) (PreH31 : (Permutation input_l sorted_l )) (PreH32 : (arr_size_pre = (Zlength (sorted_l)))) (PreH33 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition by_length_safety_wit_25 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 3)) (PreH2 : (d <> 2)) (PreH3 : (d <> 1)) (PreH4 : (d <= 9)) (PreH5 : (d >= 1)) (PreH6 : (0 <= arr_size_pre)) (PreH7 : (arr_size_pre < INT_MAX)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_105_pre_z input_l )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (0 <= k)) (PreH14 : (k < arr_size_pre)) (PreH15 : (i = ((arr_size_pre - 1 ) - k ))) (PreH16 : (0 <= i)) (PreH17 : (i < arr_size_pre)) (PreH18 : (d = (Znth (i) (sorted_l) (0)))) (PreH19 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH20 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH21 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH22 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH23 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH24 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH25 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH26 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH27 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= k)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : (sorted_int_list_by 1 sorted_l )) (PreH32 : (Permutation input_l sorted_l )) (PreH33 : (arr_size_pre = (Zlength (sorted_l)))) (PreH34 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition by_length_safety_wit_26 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 4)) (PreH2 : (d <> 3)) (PreH3 : (d <> 2)) (PreH4 : (d <> 1)) (PreH5 : (d <= 9)) (PreH6 : (d >= 1)) (PreH7 : (0 <= arr_size_pre)) (PreH8 : (arr_size_pre < INT_MAX)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_105_pre_z input_l )) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (0 <= k)) (PreH15 : (k < arr_size_pre)) (PreH16 : (i = ((arr_size_pre - 1 ) - k ))) (PreH17 : (0 <= i)) (PreH18 : (i < arr_size_pre)) (PreH19 : (d = (Znth (i) (sorted_l) (0)))) (PreH20 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH21 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH22 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH23 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH24 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH25 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH26 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH27 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH28 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH29 : (0 <= out_size)) (PreH30 : (out_size <= k)) (PreH31 : (out_size = (Zlength (output_rows)))) (PreH32 : (sorted_int_list_by 1 sorted_l )) (PreH33 : (Permutation input_l sorted_l )) (PreH34 : (arr_size_pre = (Zlength (sorted_l)))) (PreH35 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition by_length_safety_wit_27 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 5)) (PreH2 : (d <> 4)) (PreH3 : (d <> 3)) (PreH4 : (d <> 2)) (PreH5 : (d <> 1)) (PreH6 : (d <= 9)) (PreH7 : (d >= 1)) (PreH8 : (0 <= arr_size_pre)) (PreH9 : (arr_size_pre < INT_MAX)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (problem_105_pre_z input_l )) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (0 <= k)) (PreH16 : (k < arr_size_pre)) (PreH17 : (i = ((arr_size_pre - 1 ) - k ))) (PreH18 : (0 <= i)) (PreH19 : (i < arr_size_pre)) (PreH20 : (d = (Znth (i) (sorted_l) (0)))) (PreH21 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH22 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH23 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH24 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH25 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH26 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH27 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH28 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH29 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= k)) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (sorted_int_list_by 1 sorted_l )) (PreH34 : (Permutation input_l sorted_l )) (PreH35 : (arr_size_pre = (Zlength (sorted_l)))) (PreH36 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition by_length_safety_wit_28 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 6)) (PreH2 : (d <> 5)) (PreH3 : (d <> 4)) (PreH4 : (d <> 3)) (PreH5 : (d <> 2)) (PreH6 : (d <> 1)) (PreH7 : (d <= 9)) (PreH8 : (d >= 1)) (PreH9 : (0 <= arr_size_pre)) (PreH10 : (arr_size_pre < INT_MAX)) (PreH11 : (arr_size_pre = (Zlength (input_l)))) (PreH12 : (problem_105_pre_z input_l )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (tmp <> 0)) (PreH16 : (0 <= k)) (PreH17 : (k < arr_size_pre)) (PreH18 : (i = ((arr_size_pre - 1 ) - k ))) (PreH19 : (0 <= i)) (PreH20 : (i < arr_size_pre)) (PreH21 : (d = (Znth (i) (sorted_l) (0)))) (PreH22 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH23 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH24 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH25 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH26 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH27 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH28 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH29 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH30 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= k)) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : (sorted_int_list_by 1 sorted_l )) (PreH35 : (Permutation input_l sorted_l )) (PreH36 : (arr_size_pre = (Zlength (sorted_l)))) (PreH37 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition by_length_safety_wit_29 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 7)) (PreH2 : (d <> 6)) (PreH3 : (d <> 5)) (PreH4 : (d <> 4)) (PreH5 : (d <> 3)) (PreH6 : (d <> 2)) (PreH7 : (d <> 1)) (PreH8 : (d <= 9)) (PreH9 : (d >= 1)) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (0 <= k)) (PreH18 : (k < arr_size_pre)) (PreH19 : (i = ((arr_size_pre - 1 ) - k ))) (PreH20 : (0 <= i)) (PreH21 : (i < arr_size_pre)) (PreH22 : (d = (Znth (i) (sorted_l) (0)))) (PreH23 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH24 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH25 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH26 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH27 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH28 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH29 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH30 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH31 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= k)) (PreH34 : (out_size = (Zlength (output_rows)))) (PreH35 : (sorted_int_list_by 1 sorted_l )) (PreH36 : (Permutation input_l sorted_l )) (PreH37 : (arr_size_pre = (Zlength (sorted_l)))) (PreH38 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition by_length_safety_wit_30 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 1)) (PreH2 : (d <= 9)) (PreH3 : (d >= 1)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (0 <= k)) (PreH12 : (k < arr_size_pre)) (PreH13 : (i = ((arr_size_pre - 1 ) - k ))) (PreH14 : (0 <= i)) (PreH15 : (i < arr_size_pre)) (PreH16 : (d = (Znth (i) (sorted_l) (0)))) (PreH17 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH18 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH19 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH20 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH21 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH22 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH23 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH24 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH25 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= k)) (PreH28 : (out_size = (Zlength (output_rows)))) (PreH29 : (sorted_int_list_by 1 sorted_l )) (PreH30 : (Permutation input_l sorted_l )) (PreH31 : (arr_size_pre = (Zlength (sorted_l)))) (PreH32 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (one) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_31 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 2)) (PreH2 : (d <> 1)) (PreH3 : (d <= 9)) (PreH4 : (d >= 1)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (0 <= k)) (PreH13 : (k < arr_size_pre)) (PreH14 : (i = ((arr_size_pre - 1 ) - k ))) (PreH15 : (0 <= i)) (PreH16 : (i < arr_size_pre)) (PreH17 : (d = (Znth (i) (sorted_l) (0)))) (PreH18 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH19 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH20 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH21 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH22 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH23 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH24 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH25 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH26 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH27 : (0 <= out_size)) (PreH28 : (out_size <= k)) (PreH29 : (out_size = (Zlength (output_rows)))) (PreH30 : (sorted_int_list_by 1 sorted_l )) (PreH31 : (Permutation input_l sorted_l )) (PreH32 : (arr_size_pre = (Zlength (sorted_l)))) (PreH33 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (two) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_32 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 3)) (PreH2 : (d <> 2)) (PreH3 : (d <> 1)) (PreH4 : (d <= 9)) (PreH5 : (d >= 1)) (PreH6 : (0 <= arr_size_pre)) (PreH7 : (arr_size_pre < INT_MAX)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_105_pre_z input_l )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (0 <= k)) (PreH14 : (k < arr_size_pre)) (PreH15 : (i = ((arr_size_pre - 1 ) - k ))) (PreH16 : (0 <= i)) (PreH17 : (i < arr_size_pre)) (PreH18 : (d = (Znth (i) (sorted_l) (0)))) (PreH19 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH20 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH21 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH22 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH23 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH24 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH25 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH26 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH27 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= k)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : (sorted_int_list_by 1 sorted_l )) (PreH32 : (Permutation input_l sorted_l )) (PreH33 : (arr_size_pre = (Zlength (sorted_l)))) (PreH34 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (three) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_33 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 4)) (PreH2 : (d <> 3)) (PreH3 : (d <> 2)) (PreH4 : (d <> 1)) (PreH5 : (d <= 9)) (PreH6 : (d >= 1)) (PreH7 : (0 <= arr_size_pre)) (PreH8 : (arr_size_pre < INT_MAX)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_105_pre_z input_l )) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (0 <= k)) (PreH15 : (k < arr_size_pre)) (PreH16 : (i = ((arr_size_pre - 1 ) - k ))) (PreH17 : (0 <= i)) (PreH18 : (i < arr_size_pre)) (PreH19 : (d = (Znth (i) (sorted_l) (0)))) (PreH20 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH21 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH22 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH23 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH24 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH25 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH26 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH27 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH28 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH29 : (0 <= out_size)) (PreH30 : (out_size <= k)) (PreH31 : (out_size = (Zlength (output_rows)))) (PreH32 : (sorted_int_list_by 1 sorted_l )) (PreH33 : (Permutation input_l sorted_l )) (PreH34 : (arr_size_pre = (Zlength (sorted_l)))) (PreH35 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (four) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_34 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 5)) (PreH2 : (d <> 4)) (PreH3 : (d <> 3)) (PreH4 : (d <> 2)) (PreH5 : (d <> 1)) (PreH6 : (d <= 9)) (PreH7 : (d >= 1)) (PreH8 : (0 <= arr_size_pre)) (PreH9 : (arr_size_pre < INT_MAX)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (problem_105_pre_z input_l )) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (0 <= k)) (PreH16 : (k < arr_size_pre)) (PreH17 : (i = ((arr_size_pre - 1 ) - k ))) (PreH18 : (0 <= i)) (PreH19 : (i < arr_size_pre)) (PreH20 : (d = (Znth (i) (sorted_l) (0)))) (PreH21 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH22 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH23 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH24 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH25 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH26 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH27 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH28 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH29 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= k)) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (sorted_int_list_by 1 sorted_l )) (PreH34 : (Permutation input_l sorted_l )) (PreH35 : (arr_size_pre = (Zlength (sorted_l)))) (PreH36 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (five) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_35 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 6)) (PreH2 : (d <> 5)) (PreH3 : (d <> 4)) (PreH4 : (d <> 3)) (PreH5 : (d <> 2)) (PreH6 : (d <> 1)) (PreH7 : (d <= 9)) (PreH8 : (d >= 1)) (PreH9 : (0 <= arr_size_pre)) (PreH10 : (arr_size_pre < INT_MAX)) (PreH11 : (arr_size_pre = (Zlength (input_l)))) (PreH12 : (problem_105_pre_z input_l )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (tmp <> 0)) (PreH16 : (0 <= k)) (PreH17 : (k < arr_size_pre)) (PreH18 : (i = ((arr_size_pre - 1 ) - k ))) (PreH19 : (0 <= i)) (PreH20 : (i < arr_size_pre)) (PreH21 : (d = (Znth (i) (sorted_l) (0)))) (PreH22 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH23 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH24 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH25 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH26 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH27 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH28 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH29 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH30 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= k)) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : (sorted_int_list_by 1 sorted_l )) (PreH35 : (Permutation input_l sorted_l )) (PreH36 : (arr_size_pre = (Zlength (sorted_l)))) (PreH37 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (six) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_36 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 7)) (PreH2 : (d <> 6)) (PreH3 : (d <> 5)) (PreH4 : (d <> 4)) (PreH5 : (d <> 3)) (PreH6 : (d <> 2)) (PreH7 : (d <> 1)) (PreH8 : (d <= 9)) (PreH9 : (d >= 1)) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (0 <= k)) (PreH18 : (k < arr_size_pre)) (PreH19 : (i = ((arr_size_pre - 1 ) - k ))) (PreH20 : (0 <= i)) (PreH21 : (i < arr_size_pre)) (PreH22 : (d = (Znth (i) (sorted_l) (0)))) (PreH23 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH24 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH25 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH26 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH27 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH28 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH29 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH30 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH31 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= k)) (PreH34 : (out_size = (Zlength (output_rows)))) (PreH35 : (sorted_int_list_by 1 sorted_l )) (PreH36 : (Permutation input_l sorted_l )) (PreH37 : (arr_size_pre = (Zlength (sorted_l)))) (PreH38 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (seven) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_37 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows)))) (PreH36 : (sorted_int_list_by 1 sorted_l )) (PreH37 : (Permutation input_l sorted_l )) (PreH38 : (arr_size_pre = (Zlength (sorted_l)))) (PreH39 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (eight) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_38 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows)))) (PreH36 : (sorted_int_list_by 1 sorted_l )) (PreH37 : (Permutation input_l sorted_l )) (PreH38 : (arr_size_pre = (Zlength (sorted_l)))) (PreH39 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (nine) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition by_length_safety_wit_39 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 1)) (PreH2 : (d <= 9)) (PreH3 : (d >= 1)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (0 <= k)) (PreH12 : (k < arr_size_pre)) (PreH13 : (i = ((arr_size_pre - 1 ) - k ))) (PreH14 : (0 <= i)) (PreH15 : (i < arr_size_pre)) (PreH16 : (d = (Znth (i) (sorted_l) (0)))) (PreH17 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH18 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH19 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH20 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH21 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH22 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH23 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH24 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH25 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= k)) (PreH28 : (out_size = (Zlength (output_rows)))) (PreH29 : (sorted_int_list_by 1 sorted_l )) (PreH30 : (Permutation input_l sorted_l )) (PreH31 : (arr_size_pre = (Zlength (sorted_l)))) (PreH32 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (one) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_40 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 2)) (PreH2 : (d <> 1)) (PreH3 : (d <= 9)) (PreH4 : (d >= 1)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (0 <= k)) (PreH13 : (k < arr_size_pre)) (PreH14 : (i = ((arr_size_pre - 1 ) - k ))) (PreH15 : (0 <= i)) (PreH16 : (i < arr_size_pre)) (PreH17 : (d = (Znth (i) (sorted_l) (0)))) (PreH18 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH19 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH20 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH21 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH22 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH23 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH24 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH25 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH26 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH27 : (0 <= out_size)) (PreH28 : (out_size <= k)) (PreH29 : (out_size = (Zlength (output_rows)))) (PreH30 : (sorted_int_list_by 1 sorted_l )) (PreH31 : (Permutation input_l sorted_l )) (PreH32 : (arr_size_pre = (Zlength (sorted_l)))) (PreH33 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (two) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_41 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 3)) (PreH2 : (d <> 2)) (PreH3 : (d <> 1)) (PreH4 : (d <= 9)) (PreH5 : (d >= 1)) (PreH6 : (0 <= arr_size_pre)) (PreH7 : (arr_size_pre < INT_MAX)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_105_pre_z input_l )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (0 <= k)) (PreH14 : (k < arr_size_pre)) (PreH15 : (i = ((arr_size_pre - 1 ) - k ))) (PreH16 : (0 <= i)) (PreH17 : (i < arr_size_pre)) (PreH18 : (d = (Znth (i) (sorted_l) (0)))) (PreH19 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH20 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH21 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH22 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH23 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH24 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH25 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH26 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH27 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= k)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : (sorted_int_list_by 1 sorted_l )) (PreH32 : (Permutation input_l sorted_l )) (PreH33 : (arr_size_pre = (Zlength (sorted_l)))) (PreH34 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (three) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_42 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 4)) (PreH2 : (d <> 3)) (PreH3 : (d <> 2)) (PreH4 : (d <> 1)) (PreH5 : (d <= 9)) (PreH6 : (d >= 1)) (PreH7 : (0 <= arr_size_pre)) (PreH8 : (arr_size_pre < INT_MAX)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_105_pre_z input_l )) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (0 <= k)) (PreH15 : (k < arr_size_pre)) (PreH16 : (i = ((arr_size_pre - 1 ) - k ))) (PreH17 : (0 <= i)) (PreH18 : (i < arr_size_pre)) (PreH19 : (d = (Znth (i) (sorted_l) (0)))) (PreH20 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH21 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH22 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH23 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH24 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH25 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH26 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH27 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH28 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH29 : (0 <= out_size)) (PreH30 : (out_size <= k)) (PreH31 : (out_size = (Zlength (output_rows)))) (PreH32 : (sorted_int_list_by 1 sorted_l )) (PreH33 : (Permutation input_l sorted_l )) (PreH34 : (arr_size_pre = (Zlength (sorted_l)))) (PreH35 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (four) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_43 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 5)) (PreH2 : (d <> 4)) (PreH3 : (d <> 3)) (PreH4 : (d <> 2)) (PreH5 : (d <> 1)) (PreH6 : (d <= 9)) (PreH7 : (d >= 1)) (PreH8 : (0 <= arr_size_pre)) (PreH9 : (arr_size_pre < INT_MAX)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (problem_105_pre_z input_l )) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (0 <= k)) (PreH16 : (k < arr_size_pre)) (PreH17 : (i = ((arr_size_pre - 1 ) - k ))) (PreH18 : (0 <= i)) (PreH19 : (i < arr_size_pre)) (PreH20 : (d = (Znth (i) (sorted_l) (0)))) (PreH21 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH22 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH23 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH24 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH25 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH26 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH27 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH28 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH29 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= k)) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (sorted_int_list_by 1 sorted_l )) (PreH34 : (Permutation input_l sorted_l )) (PreH35 : (arr_size_pre = (Zlength (sorted_l)))) (PreH36 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (five) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_44 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 6)) (PreH2 : (d <> 5)) (PreH3 : (d <> 4)) (PreH4 : (d <> 3)) (PreH5 : (d <> 2)) (PreH6 : (d <> 1)) (PreH7 : (d <= 9)) (PreH8 : (d >= 1)) (PreH9 : (0 <= arr_size_pre)) (PreH10 : (arr_size_pre < INT_MAX)) (PreH11 : (arr_size_pre = (Zlength (input_l)))) (PreH12 : (problem_105_pre_z input_l )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (tmp <> 0)) (PreH16 : (0 <= k)) (PreH17 : (k < arr_size_pre)) (PreH18 : (i = ((arr_size_pre - 1 ) - k ))) (PreH19 : (0 <= i)) (PreH20 : (i < arr_size_pre)) (PreH21 : (d = (Znth (i) (sorted_l) (0)))) (PreH22 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH23 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH24 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH25 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH26 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH27 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH28 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH29 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH30 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= k)) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : (sorted_int_list_by 1 sorted_l )) (PreH35 : (Permutation input_l sorted_l )) (PreH36 : (arr_size_pre = (Zlength (sorted_l)))) (PreH37 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (six) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_45 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 7)) (PreH2 : (d <> 6)) (PreH3 : (d <> 5)) (PreH4 : (d <> 4)) (PreH5 : (d <> 3)) (PreH6 : (d <> 2)) (PreH7 : (d <> 1)) (PreH8 : (d <= 9)) (PreH9 : (d >= 1)) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (0 <= k)) (PreH18 : (k < arr_size_pre)) (PreH19 : (i = ((arr_size_pre - 1 ) - k ))) (PreH20 : (0 <= i)) (PreH21 : (i < arr_size_pre)) (PreH22 : (d = (Znth (i) (sorted_l) (0)))) (PreH23 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH24 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH25 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH26 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH27 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH28 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH29 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH30 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH31 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= k)) (PreH34 : (out_size = (Zlength (output_rows)))) (PreH35 : (sorted_int_list_by 1 sorted_l )) (PreH36 : (Permutation input_l sorted_l )) (PreH37 : (arr_size_pre = (Zlength (sorted_l)))) (PreH38 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (seven) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_46 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows)))) (PreH36 : (sorted_int_list_by 1 sorted_l )) (PreH37 : (Permutation input_l sorted_l )) (PreH38 : (arr_size_pre = (Zlength (sorted_l)))) (PreH39 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (eight) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_47 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows)))) (PreH36 : (sorted_int_list_by 1 sorted_l )) (PreH37 : (Permutation input_l sorted_l )) (PreH38 : (arr_size_pre = (Zlength (sorted_l)))) (PreH39 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs) ((cons (nine) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> (out_size + 1 ))
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_48 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d < 1)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k < arr_size_pre)) (PreH11 : (i = ((arr_size_pre - 1 ) - k ))) (PreH12 : (0 <= i)) (PreH13 : (i < arr_size_pre)) (PreH14 : (d = (Znth (i) (sorted_l) (0)))) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition by_length_safety_wit_49 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d > 9)) (PreH2 : (d >= 1)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (tmp <> 0)) (PreH10 : (0 <= k)) (PreH11 : (k < arr_size_pre)) (PreH12 : (i = ((arr_size_pre - 1 ) - k ))) (PreH13 : (0 <= i)) (PreH14 : (i < arr_size_pre)) (PreH15 : (d = (Znth (i) (sorted_l) (0)))) (PreH16 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH17 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH18 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH19 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH20 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH21 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH22 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH23 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH24 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= k)) (PreH27 : (out_size = (Zlength (output_rows)))) (PreH28 : (sorted_int_list_by 1 sorted_l )) (PreH29 : (Permutation input_l sorted_l )) (PreH30 : (arr_size_pre = (Zlength (sorted_l)))) (PreH31 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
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
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg retval_3 0 0 (copy_prefix_105 (input_l) (0)) )
  **  (IntArray.undef_seg retval_3 0 arr_size_pre )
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
  “ ((copy_prefix_105 (input_l) (0)) = (@nil Z)) ”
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
  “ ((copy_prefix_105 (input_l) (0)) = (@nil Z)) ”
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
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (out_size = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= arr_size_pre)) ,
  (IntArray.seg tmp 0 (i + 1 ) (app ((copy_prefix_105 (input_l) (i))) ((cons ((Znth i input_l 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 (i + 1 ) (copy_prefix_105 (input_l) ((i + 1 ))) )
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (out_size = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= arr_size_pre)) ,
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((app ((copy_prefix_105 (input_l) (i))) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (copy_prefix_105 (input_l) ((i + 1 )))) ”
  &&  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_2_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (out_size = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= arr_size_pre)) ,
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ ((app ((copy_prefix_105 (input_l) (i))) ((cons ((Znth i input_l 0)) ((@nil Z))))) = (copy_prefix_105 (input_l) ((i + 1 )))) ”
.

Definition by_length_entail_wit_2_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (out_size = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= arr_size_pre)) ,
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_3 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i >= arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (out_size = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= arr_size_pre)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 i (copy_prefix_105 (input_l) (i)) )
  **  (IntArray.undef_seg tmp i arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out_size = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (i >= arr_size_pre)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (out_size = 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= arr_size_pre)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg tmp 0 i (copy_prefix_105 (input_l) (i)) )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_3_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (i >= INT_MIN)) (PreH3 : (i >= arr_size_pre)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (out_size = 0)) (PreH12 : (0 <= i)) (PreH13 : (i <= arr_size_pre)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg tmp 0 i (copy_prefix_105 (input_l) (i)) )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_4 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (out_size = 0)) ,
  (IntArray.full tmp arr_size_pre sorted_full_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (sorted_l: (@list Z))  (nine: Z)  (eight: Z)  (seven: Z)  (six: Z)  (five: Z)  (four: Z)  (three: Z)  (two: Z)  (one: Z) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ”
  &&  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (out_size = 0)) ,
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (Permutation input_l sorted_full_l ) ” 
  &&  “ (sorted_int_list_by 1 sorted_full_l ) ”
  &&  ((( &( "one" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (1)))
  **  ((( &( "two" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (2)))
  **  ((( &( "three" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (3)))
  **  ((( &( "four" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (4)))
  **  ((( &( "five" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (5)))
  **  ((( &( "six" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (6)))
  **  ((( &( "seven" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (7)))
  **  ((( &( "eight" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (8)))
  **  ((( &( "nine" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (9)))
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_4_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (out_size = 0)) ,
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (Permutation input_l sorted_full_l ) ”
.

Definition by_length_entail_wit_4_split_goal_2 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (out_size = 0)) ,
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (sorted_int_list_by 1 sorted_full_l ) ”
.

Definition by_length_entail_wit_4_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (sorted_full_l: (@list Z)) (sorted_l_2: (@list Z)) (PreH1 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH2 : (arr_size_pre = (Zlength (sorted_full_l)))) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre <= arr_size_pre)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : ((sublist (0) (arr_size_pre) (sorted_full_l)) = sorted_l_2)) (PreH8 : (sorted_int_list_by 1 sorted_l_2 )) (PreH9 : (Permutation input_l sorted_l_2 )) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (out_size = 0)) ,
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  ((( &( "one" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (1)))
  **  ((( &( "two" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (2)))
  **  ((( &( "three" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (3)))
  **  ((( &( "four" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (4)))
  **  ((( &( "five" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (5)))
  **  ((( &( "six" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (6)))
  **  ((( &( "seven" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (7)))
  **  ((( &( "eight" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (8)))
  **  ((( &( "nine" ) )) # Ptr  |-> (digit_ptr_105 (LitMap) (9)))
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_5 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (PreH1 : (0 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (arr_size_pre = (Zlength (input_l)))) (PreH4 : (problem_105_pre_z input_l )) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (out_size = 0)) (PreH9 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH10 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH11 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH12 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH13 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH14 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH15 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH16 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH17 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH18 : (sorted_int_list_by 1 sorted_l_2 )) (PreH19 : (Permutation input_l sorted_l_2 )) (PreH20 : (arr_size_pre = (Zlength (sorted_l_2)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z)))  (i: Z) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= 0) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= 0) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - 0 )) (arr_size_pre))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (PreH1 : (0 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (arr_size_pre = (Zlength (input_l)))) (PreH4 : (problem_105_pre_z input_l )) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (out_size = 0)) (PreH9 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH10 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH11 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH12 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH13 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH14 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH15 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH16 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH17 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH18 : (sorted_int_list_by 1 sorted_l_2 )) (PreH19 : (Permutation input_l sorted_l_2 )) (PreH20 : (arr_size_pre = (Zlength (sorted_l_2)))) ,
  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (i: Z) ,
  “ (0 = out_size) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= 0) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= 0) ” 
  &&  “ (out_size = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - 0 )) (arr_size_pre))))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l_2))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_6 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_ptrs_2: (@list Z)) (sorted_l: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (IntArray.full tmp arr_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (sorted_l_2: (@list Z)) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (((arr_size_pre - 1 ) - k ) = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (((arr_size_pre - 1 ) - k ) < arr_size_pre) ” 
  &&  “ ((Znth ((arr_size_pre - 1 ) - k ) sorted_l 0) = (Znth (((arr_size_pre - 1 ) - k )) (sorted_l_2) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l_2 ) ” 
  &&  “ (Permutation input_l sorted_l_2 ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l_2))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size_pre - 1 ) - k ) sorted_l 0) = (Znth (((arr_size_pre - 1 ) - k )) (sorted_l) (0))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_6_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((Znth ((arr_size_pre - 1 ) - k ) sorted_l 0) = (Znth (((arr_size_pre - 1 ) - k )) (sorted_l) (0))) ”
.

Definition by_length_entail_wit_6_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_1 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 1)) (PreH2 : (d <= 9)) (PreH3 : (d >= 1)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (0 <= k)) (PreH12 : (k < arr_size_pre)) (PreH13 : (i = ((arr_size_pre - 1 ) - k ))) (PreH14 : (0 <= i)) (PreH15 : (i < arr_size_pre)) (PreH16 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH17 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH18 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH19 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH20 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH21 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH22 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH23 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH24 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH25 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= k)) (PreH28 : (out_size = (Zlength (output_rows_2)))) (PreH29 : (sorted_int_list_by 1 sorted_l_2 )) (PreH30 : (Permutation input_l sorted_l_2 )) (PreH31 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH32 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (one) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 1)) (PreH2 : (d <= 9)) (PreH3 : (d >= 1)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (0 <= k)) (PreH12 : (k < arr_size_pre)) (PreH13 : (i = ((arr_size_pre - 1 ) - k ))) (PreH14 : (0 <= i)) (PreH15 : (i < arr_size_pre)) (PreH16 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH17 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH18 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH19 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH20 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH21 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH22 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH23 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH24 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH25 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= k)) (PreH28 : (out_size = (Zlength (output_rows_2)))) (PreH29 : (sorted_int_list_by 1 sorted_l_2 )) (PreH30 : (Permutation input_l sorted_l_2 )) (PreH31 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH32 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_1_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 1)) (PreH2 : (d <= 9)) (PreH3 : (d >= 1)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (0 <= k)) (PreH12 : (k < arr_size_pre)) (PreH13 : (i = ((arr_size_pre - 1 ) - k ))) (PreH14 : (0 <= i)) (PreH15 : (i < arr_size_pre)) (PreH16 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH17 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH18 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH19 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH20 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH21 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH22 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH23 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH24 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH25 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= k)) (PreH28 : (out_size = (Zlength (output_rows_2)))) (PreH29 : (sorted_int_list_by 1 sorted_l_2 )) (PreH30 : (Permutation input_l sorted_l_2 )) (PreH31 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH32 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_1_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 1)) (PreH2 : (d <= 9)) (PreH3 : (d >= 1)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (0 <= k)) (PreH12 : (k < arr_size_pre)) (PreH13 : (i = ((arr_size_pre - 1 ) - k ))) (PreH14 : (0 <= i)) (PreH15 : (i < arr_size_pre)) (PreH16 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH17 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH18 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH19 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH20 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH21 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH22 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH23 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH24 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH25 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= k)) (PreH28 : (out_size = (Zlength (output_rows_2)))) (PreH29 : (sorted_int_list_by 1 sorted_l_2 )) (PreH30 : (Permutation input_l sorted_l_2 )) (PreH31 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH32 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_2 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 2)) (PreH2 : (d <> 1)) (PreH3 : (d <= 9)) (PreH4 : (d >= 1)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (0 <= k)) (PreH13 : (k < arr_size_pre)) (PreH14 : (i = ((arr_size_pre - 1 ) - k ))) (PreH15 : (0 <= i)) (PreH16 : (i < arr_size_pre)) (PreH17 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH18 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH19 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH20 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH21 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH22 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH23 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH24 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH25 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH26 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH27 : (0 <= out_size)) (PreH28 : (out_size <= k)) (PreH29 : (out_size = (Zlength (output_rows_2)))) (PreH30 : (sorted_int_list_by 1 sorted_l_2 )) (PreH31 : (Permutation input_l sorted_l_2 )) (PreH32 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH33 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (two) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 2)) (PreH2 : (d <> 1)) (PreH3 : (d <= 9)) (PreH4 : (d >= 1)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (0 <= k)) (PreH13 : (k < arr_size_pre)) (PreH14 : (i = ((arr_size_pre - 1 ) - k ))) (PreH15 : (0 <= i)) (PreH16 : (i < arr_size_pre)) (PreH17 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH18 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH19 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH20 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH21 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH22 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH23 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH24 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH25 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH26 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH27 : (0 <= out_size)) (PreH28 : (out_size <= k)) (PreH29 : (out_size = (Zlength (output_rows_2)))) (PreH30 : (sorted_int_list_by 1 sorted_l_2 )) (PreH31 : (Permutation input_l sorted_l_2 )) (PreH32 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH33 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_2_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 2)) (PreH2 : (d <> 1)) (PreH3 : (d <= 9)) (PreH4 : (d >= 1)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (0 <= k)) (PreH13 : (k < arr_size_pre)) (PreH14 : (i = ((arr_size_pre - 1 ) - k ))) (PreH15 : (0 <= i)) (PreH16 : (i < arr_size_pre)) (PreH17 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH18 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH19 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH20 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH21 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH22 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH23 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH24 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH25 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH26 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH27 : (0 <= out_size)) (PreH28 : (out_size <= k)) (PreH29 : (out_size = (Zlength (output_rows_2)))) (PreH30 : (sorted_int_list_by 1 sorted_l_2 )) (PreH31 : (Permutation input_l sorted_l_2 )) (PreH32 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH33 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_2_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 2)) (PreH2 : (d <> 1)) (PreH3 : (d <= 9)) (PreH4 : (d >= 1)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (0 <= k)) (PreH13 : (k < arr_size_pre)) (PreH14 : (i = ((arr_size_pre - 1 ) - k ))) (PreH15 : (0 <= i)) (PreH16 : (i < arr_size_pre)) (PreH17 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH18 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH19 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH20 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH21 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH22 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH23 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH24 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH25 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH26 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH27 : (0 <= out_size)) (PreH28 : (out_size <= k)) (PreH29 : (out_size = (Zlength (output_rows_2)))) (PreH30 : (sorted_int_list_by 1 sorted_l_2 )) (PreH31 : (Permutation input_l sorted_l_2 )) (PreH32 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH33 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_3 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 3)) (PreH2 : (d <> 2)) (PreH3 : (d <> 1)) (PreH4 : (d <= 9)) (PreH5 : (d >= 1)) (PreH6 : (0 <= arr_size_pre)) (PreH7 : (arr_size_pre < INT_MAX)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_105_pre_z input_l )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (0 <= k)) (PreH14 : (k < arr_size_pre)) (PreH15 : (i = ((arr_size_pre - 1 ) - k ))) (PreH16 : (0 <= i)) (PreH17 : (i < arr_size_pre)) (PreH18 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH19 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH20 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH21 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH22 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH23 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH24 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH25 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH26 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH27 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= k)) (PreH30 : (out_size = (Zlength (output_rows_2)))) (PreH31 : (sorted_int_list_by 1 sorted_l_2 )) (PreH32 : (Permutation input_l sorted_l_2 )) (PreH33 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH34 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (three) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 3)) (PreH2 : (d <> 2)) (PreH3 : (d <> 1)) (PreH4 : (d <= 9)) (PreH5 : (d >= 1)) (PreH6 : (0 <= arr_size_pre)) (PreH7 : (arr_size_pre < INT_MAX)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_105_pre_z input_l )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (0 <= k)) (PreH14 : (k < arr_size_pre)) (PreH15 : (i = ((arr_size_pre - 1 ) - k ))) (PreH16 : (0 <= i)) (PreH17 : (i < arr_size_pre)) (PreH18 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH19 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH20 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH21 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH22 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH23 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH24 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH25 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH26 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH27 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= k)) (PreH30 : (out_size = (Zlength (output_rows_2)))) (PreH31 : (sorted_int_list_by 1 sorted_l_2 )) (PreH32 : (Permutation input_l sorted_l_2 )) (PreH33 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH34 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_3_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 3)) (PreH2 : (d <> 2)) (PreH3 : (d <> 1)) (PreH4 : (d <= 9)) (PreH5 : (d >= 1)) (PreH6 : (0 <= arr_size_pre)) (PreH7 : (arr_size_pre < INT_MAX)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_105_pre_z input_l )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (0 <= k)) (PreH14 : (k < arr_size_pre)) (PreH15 : (i = ((arr_size_pre - 1 ) - k ))) (PreH16 : (0 <= i)) (PreH17 : (i < arr_size_pre)) (PreH18 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH19 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH20 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH21 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH22 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH23 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH24 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH25 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH26 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH27 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= k)) (PreH30 : (out_size = (Zlength (output_rows_2)))) (PreH31 : (sorted_int_list_by 1 sorted_l_2 )) (PreH32 : (Permutation input_l sorted_l_2 )) (PreH33 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH34 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_3_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 3)) (PreH2 : (d <> 2)) (PreH3 : (d <> 1)) (PreH4 : (d <= 9)) (PreH5 : (d >= 1)) (PreH6 : (0 <= arr_size_pre)) (PreH7 : (arr_size_pre < INT_MAX)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_105_pre_z input_l )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (0 <= k)) (PreH14 : (k < arr_size_pre)) (PreH15 : (i = ((arr_size_pre - 1 ) - k ))) (PreH16 : (0 <= i)) (PreH17 : (i < arr_size_pre)) (PreH18 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH19 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH20 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH21 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH22 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH23 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH24 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH25 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH26 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH27 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= k)) (PreH30 : (out_size = (Zlength (output_rows_2)))) (PreH31 : (sorted_int_list_by 1 sorted_l_2 )) (PreH32 : (Permutation input_l sorted_l_2 )) (PreH33 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH34 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_4 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 4)) (PreH2 : (d <> 3)) (PreH3 : (d <> 2)) (PreH4 : (d <> 1)) (PreH5 : (d <= 9)) (PreH6 : (d >= 1)) (PreH7 : (0 <= arr_size_pre)) (PreH8 : (arr_size_pre < INT_MAX)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_105_pre_z input_l )) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (0 <= k)) (PreH15 : (k < arr_size_pre)) (PreH16 : (i = ((arr_size_pre - 1 ) - k ))) (PreH17 : (0 <= i)) (PreH18 : (i < arr_size_pre)) (PreH19 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH20 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH21 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH22 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH23 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH24 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH25 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH26 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH27 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH28 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH29 : (0 <= out_size)) (PreH30 : (out_size <= k)) (PreH31 : (out_size = (Zlength (output_rows_2)))) (PreH32 : (sorted_int_list_by 1 sorted_l_2 )) (PreH33 : (Permutation input_l sorted_l_2 )) (PreH34 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH35 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (four) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 4)) (PreH2 : (d <> 3)) (PreH3 : (d <> 2)) (PreH4 : (d <> 1)) (PreH5 : (d <= 9)) (PreH6 : (d >= 1)) (PreH7 : (0 <= arr_size_pre)) (PreH8 : (arr_size_pre < INT_MAX)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_105_pre_z input_l )) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (0 <= k)) (PreH15 : (k < arr_size_pre)) (PreH16 : (i = ((arr_size_pre - 1 ) - k ))) (PreH17 : (0 <= i)) (PreH18 : (i < arr_size_pre)) (PreH19 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH20 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH21 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH22 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH23 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH24 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH25 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH26 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH27 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH28 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH29 : (0 <= out_size)) (PreH30 : (out_size <= k)) (PreH31 : (out_size = (Zlength (output_rows_2)))) (PreH32 : (sorted_int_list_by 1 sorted_l_2 )) (PreH33 : (Permutation input_l sorted_l_2 )) (PreH34 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH35 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_4_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 4)) (PreH2 : (d <> 3)) (PreH3 : (d <> 2)) (PreH4 : (d <> 1)) (PreH5 : (d <= 9)) (PreH6 : (d >= 1)) (PreH7 : (0 <= arr_size_pre)) (PreH8 : (arr_size_pre < INT_MAX)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_105_pre_z input_l )) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (0 <= k)) (PreH15 : (k < arr_size_pre)) (PreH16 : (i = ((arr_size_pre - 1 ) - k ))) (PreH17 : (0 <= i)) (PreH18 : (i < arr_size_pre)) (PreH19 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH20 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH21 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH22 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH23 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH24 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH25 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH26 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH27 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH28 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH29 : (0 <= out_size)) (PreH30 : (out_size <= k)) (PreH31 : (out_size = (Zlength (output_rows_2)))) (PreH32 : (sorted_int_list_by 1 sorted_l_2 )) (PreH33 : (Permutation input_l sorted_l_2 )) (PreH34 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH35 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_4_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 4)) (PreH2 : (d <> 3)) (PreH3 : (d <> 2)) (PreH4 : (d <> 1)) (PreH5 : (d <= 9)) (PreH6 : (d >= 1)) (PreH7 : (0 <= arr_size_pre)) (PreH8 : (arr_size_pre < INT_MAX)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_105_pre_z input_l )) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (0 <= k)) (PreH15 : (k < arr_size_pre)) (PreH16 : (i = ((arr_size_pre - 1 ) - k ))) (PreH17 : (0 <= i)) (PreH18 : (i < arr_size_pre)) (PreH19 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH20 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH21 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH22 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH23 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH24 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH25 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH26 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH27 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH28 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH29 : (0 <= out_size)) (PreH30 : (out_size <= k)) (PreH31 : (out_size = (Zlength (output_rows_2)))) (PreH32 : (sorted_int_list_by 1 sorted_l_2 )) (PreH33 : (Permutation input_l sorted_l_2 )) (PreH34 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH35 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_5 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 5)) (PreH2 : (d <> 4)) (PreH3 : (d <> 3)) (PreH4 : (d <> 2)) (PreH5 : (d <> 1)) (PreH6 : (d <= 9)) (PreH7 : (d >= 1)) (PreH8 : (0 <= arr_size_pre)) (PreH9 : (arr_size_pre < INT_MAX)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (problem_105_pre_z input_l )) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (0 <= k)) (PreH16 : (k < arr_size_pre)) (PreH17 : (i = ((arr_size_pre - 1 ) - k ))) (PreH18 : (0 <= i)) (PreH19 : (i < arr_size_pre)) (PreH20 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH21 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH22 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH23 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH24 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH25 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH26 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH27 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH28 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH29 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= k)) (PreH32 : (out_size = (Zlength (output_rows_2)))) (PreH33 : (sorted_int_list_by 1 sorted_l_2 )) (PreH34 : (Permutation input_l sorted_l_2 )) (PreH35 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH36 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (five) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 5)) (PreH2 : (d <> 4)) (PreH3 : (d <> 3)) (PreH4 : (d <> 2)) (PreH5 : (d <> 1)) (PreH6 : (d <= 9)) (PreH7 : (d >= 1)) (PreH8 : (0 <= arr_size_pre)) (PreH9 : (arr_size_pre < INT_MAX)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (problem_105_pre_z input_l )) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (0 <= k)) (PreH16 : (k < arr_size_pre)) (PreH17 : (i = ((arr_size_pre - 1 ) - k ))) (PreH18 : (0 <= i)) (PreH19 : (i < arr_size_pre)) (PreH20 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH21 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH22 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH23 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH24 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH25 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH26 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH27 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH28 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH29 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= k)) (PreH32 : (out_size = (Zlength (output_rows_2)))) (PreH33 : (sorted_int_list_by 1 sorted_l_2 )) (PreH34 : (Permutation input_l sorted_l_2 )) (PreH35 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH36 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_5_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 5)) (PreH2 : (d <> 4)) (PreH3 : (d <> 3)) (PreH4 : (d <> 2)) (PreH5 : (d <> 1)) (PreH6 : (d <= 9)) (PreH7 : (d >= 1)) (PreH8 : (0 <= arr_size_pre)) (PreH9 : (arr_size_pre < INT_MAX)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (problem_105_pre_z input_l )) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (0 <= k)) (PreH16 : (k < arr_size_pre)) (PreH17 : (i = ((arr_size_pre - 1 ) - k ))) (PreH18 : (0 <= i)) (PreH19 : (i < arr_size_pre)) (PreH20 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH21 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH22 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH23 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH24 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH25 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH26 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH27 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH28 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH29 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= k)) (PreH32 : (out_size = (Zlength (output_rows_2)))) (PreH33 : (sorted_int_list_by 1 sorted_l_2 )) (PreH34 : (Permutation input_l sorted_l_2 )) (PreH35 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH36 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_5_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 5)) (PreH2 : (d <> 4)) (PreH3 : (d <> 3)) (PreH4 : (d <> 2)) (PreH5 : (d <> 1)) (PreH6 : (d <= 9)) (PreH7 : (d >= 1)) (PreH8 : (0 <= arr_size_pre)) (PreH9 : (arr_size_pre < INT_MAX)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (problem_105_pre_z input_l )) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (0 <= k)) (PreH16 : (k < arr_size_pre)) (PreH17 : (i = ((arr_size_pre - 1 ) - k ))) (PreH18 : (0 <= i)) (PreH19 : (i < arr_size_pre)) (PreH20 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH21 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH22 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH23 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH24 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH25 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH26 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH27 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH28 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH29 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= k)) (PreH32 : (out_size = (Zlength (output_rows_2)))) (PreH33 : (sorted_int_list_by 1 sorted_l_2 )) (PreH34 : (Permutation input_l sorted_l_2 )) (PreH35 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH36 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_6 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 6)) (PreH2 : (d <> 5)) (PreH3 : (d <> 4)) (PreH4 : (d <> 3)) (PreH5 : (d <> 2)) (PreH6 : (d <> 1)) (PreH7 : (d <= 9)) (PreH8 : (d >= 1)) (PreH9 : (0 <= arr_size_pre)) (PreH10 : (arr_size_pre < INT_MAX)) (PreH11 : (arr_size_pre = (Zlength (input_l)))) (PreH12 : (problem_105_pre_z input_l )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (tmp <> 0)) (PreH16 : (0 <= k)) (PreH17 : (k < arr_size_pre)) (PreH18 : (i = ((arr_size_pre - 1 ) - k ))) (PreH19 : (0 <= i)) (PreH20 : (i < arr_size_pre)) (PreH21 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH22 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH23 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH24 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH25 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH26 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH27 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH28 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH29 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH30 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= k)) (PreH33 : (out_size = (Zlength (output_rows_2)))) (PreH34 : (sorted_int_list_by 1 sorted_l_2 )) (PreH35 : (Permutation input_l sorted_l_2 )) (PreH36 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH37 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (six) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 6)) (PreH2 : (d <> 5)) (PreH3 : (d <> 4)) (PreH4 : (d <> 3)) (PreH5 : (d <> 2)) (PreH6 : (d <> 1)) (PreH7 : (d <= 9)) (PreH8 : (d >= 1)) (PreH9 : (0 <= arr_size_pre)) (PreH10 : (arr_size_pre < INT_MAX)) (PreH11 : (arr_size_pre = (Zlength (input_l)))) (PreH12 : (problem_105_pre_z input_l )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (tmp <> 0)) (PreH16 : (0 <= k)) (PreH17 : (k < arr_size_pre)) (PreH18 : (i = ((arr_size_pre - 1 ) - k ))) (PreH19 : (0 <= i)) (PreH20 : (i < arr_size_pre)) (PreH21 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH22 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH23 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH24 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH25 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH26 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH27 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH28 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH29 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH30 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= k)) (PreH33 : (out_size = (Zlength (output_rows_2)))) (PreH34 : (sorted_int_list_by 1 sorted_l_2 )) (PreH35 : (Permutation input_l sorted_l_2 )) (PreH36 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH37 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_6_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 6)) (PreH2 : (d <> 5)) (PreH3 : (d <> 4)) (PreH4 : (d <> 3)) (PreH5 : (d <> 2)) (PreH6 : (d <> 1)) (PreH7 : (d <= 9)) (PreH8 : (d >= 1)) (PreH9 : (0 <= arr_size_pre)) (PreH10 : (arr_size_pre < INT_MAX)) (PreH11 : (arr_size_pre = (Zlength (input_l)))) (PreH12 : (problem_105_pre_z input_l )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (tmp <> 0)) (PreH16 : (0 <= k)) (PreH17 : (k < arr_size_pre)) (PreH18 : (i = ((arr_size_pre - 1 ) - k ))) (PreH19 : (0 <= i)) (PreH20 : (i < arr_size_pre)) (PreH21 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH22 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH23 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH24 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH25 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH26 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH27 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH28 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH29 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH30 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= k)) (PreH33 : (out_size = (Zlength (output_rows_2)))) (PreH34 : (sorted_int_list_by 1 sorted_l_2 )) (PreH35 : (Permutation input_l sorted_l_2 )) (PreH36 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH37 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_6_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 6)) (PreH2 : (d <> 5)) (PreH3 : (d <> 4)) (PreH4 : (d <> 3)) (PreH5 : (d <> 2)) (PreH6 : (d <> 1)) (PreH7 : (d <= 9)) (PreH8 : (d >= 1)) (PreH9 : (0 <= arr_size_pre)) (PreH10 : (arr_size_pre < INT_MAX)) (PreH11 : (arr_size_pre = (Zlength (input_l)))) (PreH12 : (problem_105_pre_z input_l )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (tmp <> 0)) (PreH16 : (0 <= k)) (PreH17 : (k < arr_size_pre)) (PreH18 : (i = ((arr_size_pre - 1 ) - k ))) (PreH19 : (0 <= i)) (PreH20 : (i < arr_size_pre)) (PreH21 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH22 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH23 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH24 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH25 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH26 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH27 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH28 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH29 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH30 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= k)) (PreH33 : (out_size = (Zlength (output_rows_2)))) (PreH34 : (sorted_int_list_by 1 sorted_l_2 )) (PreH35 : (Permutation input_l sorted_l_2 )) (PreH36 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH37 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_7 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 7)) (PreH2 : (d <> 6)) (PreH3 : (d <> 5)) (PreH4 : (d <> 4)) (PreH5 : (d <> 3)) (PreH6 : (d <> 2)) (PreH7 : (d <> 1)) (PreH8 : (d <= 9)) (PreH9 : (d >= 1)) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (0 <= k)) (PreH18 : (k < arr_size_pre)) (PreH19 : (i = ((arr_size_pre - 1 ) - k ))) (PreH20 : (0 <= i)) (PreH21 : (i < arr_size_pre)) (PreH22 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH23 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH24 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH25 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH26 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH27 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH28 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH29 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH30 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH31 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= k)) (PreH34 : (out_size = (Zlength (output_rows_2)))) (PreH35 : (sorted_int_list_by 1 sorted_l_2 )) (PreH36 : (Permutation input_l sorted_l_2 )) (PreH37 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH38 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (seven) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 7)) (PreH2 : (d <> 6)) (PreH3 : (d <> 5)) (PreH4 : (d <> 4)) (PreH5 : (d <> 3)) (PreH6 : (d <> 2)) (PreH7 : (d <> 1)) (PreH8 : (d <= 9)) (PreH9 : (d >= 1)) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (0 <= k)) (PreH18 : (k < arr_size_pre)) (PreH19 : (i = ((arr_size_pre - 1 ) - k ))) (PreH20 : (0 <= i)) (PreH21 : (i < arr_size_pre)) (PreH22 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH23 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH24 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH25 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH26 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH27 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH28 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH29 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH30 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH31 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= k)) (PreH34 : (out_size = (Zlength (output_rows_2)))) (PreH35 : (sorted_int_list_by 1 sorted_l_2 )) (PreH36 : (Permutation input_l sorted_l_2 )) (PreH37 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH38 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_7_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 7)) (PreH2 : (d <> 6)) (PreH3 : (d <> 5)) (PreH4 : (d <> 4)) (PreH5 : (d <> 3)) (PreH6 : (d <> 2)) (PreH7 : (d <> 1)) (PreH8 : (d <= 9)) (PreH9 : (d >= 1)) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (0 <= k)) (PreH18 : (k < arr_size_pre)) (PreH19 : (i = ((arr_size_pre - 1 ) - k ))) (PreH20 : (0 <= i)) (PreH21 : (i < arr_size_pre)) (PreH22 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH23 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH24 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH25 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH26 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH27 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH28 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH29 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH30 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH31 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= k)) (PreH34 : (out_size = (Zlength (output_rows_2)))) (PreH35 : (sorted_int_list_by 1 sorted_l_2 )) (PreH36 : (Permutation input_l sorted_l_2 )) (PreH37 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH38 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_7_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 7)) (PreH2 : (d <> 6)) (PreH3 : (d <> 5)) (PreH4 : (d <> 4)) (PreH5 : (d <> 3)) (PreH6 : (d <> 2)) (PreH7 : (d <> 1)) (PreH8 : (d <= 9)) (PreH9 : (d >= 1)) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (0 <= k)) (PreH18 : (k < arr_size_pre)) (PreH19 : (i = ((arr_size_pre - 1 ) - k ))) (PreH20 : (0 <= i)) (PreH21 : (i < arr_size_pre)) (PreH22 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH23 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH24 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH25 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH26 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH27 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH28 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH29 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH30 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH31 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= k)) (PreH34 : (out_size = (Zlength (output_rows_2)))) (PreH35 : (sorted_int_list_by 1 sorted_l_2 )) (PreH36 : (Permutation input_l sorted_l_2 )) (PreH37 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH38 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_8 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows_2)))) (PreH36 : (sorted_int_list_by 1 sorted_l_2 )) (PreH37 : (Permutation input_l sorted_l_2 )) (PreH38 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH39 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (eight) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows_2)))) (PreH36 : (sorted_int_list_by 1 sorted_l_2 )) (PreH37 : (Permutation input_l sorted_l_2 )) (PreH38 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH39 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_8_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows_2)))) (PreH36 : (sorted_int_list_by 1 sorted_l_2 )) (PreH37 : (Permutation input_l sorted_l_2 )) (PreH38 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH39 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_8_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows_2)))) (PreH36 : (sorted_int_list_by 1 sorted_l_2 )) (PreH37 : (Permutation input_l sorted_l_2 )) (PreH38 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH39 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_9 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows_2)))) (PreH36 : (sorted_int_list_by 1 sorted_l_2 )) (PreH37 : (Permutation input_l sorted_l_2 )) (PreH38 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH39 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data 0 (out_size + 1 ) (app (output_ptrs_2) ((cons (nine) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= (out_size + 1 )) ” 
  &&  “ ((out_size + 1 ) <= (k + 1 )) ” 
  &&  “ ((out_size + 1 ) = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 (out_size + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows_2)))) (PreH36 : (sorted_int_list_by 1 sorted_l_2 )) (PreH37 : (Permutation input_l sorted_l_2 )) (PreH38 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH39 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_9_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows_2)))) (PreH36 : (sorted_int_list_by 1 sorted_l_2 )) (PreH37 : (Permutation input_l sorted_l_2 )) (PreH38 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH39 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ ((out_size + 1 ) = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_9_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows_2)))) (PreH36 : (sorted_int_list_by 1 sorted_l_2 )) (PreH37 : (Permutation input_l sorted_l_2 )) (PreH38 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH39 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_10 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d < 1)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k < arr_size_pre)) (PreH11 : (i = ((arr_size_pre - 1 ) - k ))) (PreH12 : (0 <= i)) (PreH13 : (i < arr_size_pre)) (PreH14 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l_2 )) (PreH28 : (Permutation input_l sorted_l_2 )) (PreH29 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (k + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d < 1)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k < arr_size_pre)) (PreH11 : (i = ((arr_size_pre - 1 ) - k ))) (PreH12 : (0 <= i)) (PreH13 : (i < arr_size_pre)) (PreH14 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l_2 )) (PreH28 : (Permutation input_l sorted_l_2 )) (PreH29 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ (out_size = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ” 
  &&  “ (INT_MIN <= d) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_10_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d < 1)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k < arr_size_pre)) (PreH11 : (i = ((arr_size_pre - 1 ) - k ))) (PreH12 : (0 <= i)) (PreH13 : (i < arr_size_pre)) (PreH14 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l_2 )) (PreH28 : (Permutation input_l sorted_l_2 )) (PreH29 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ (out_size = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_10_split_goal_2 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d < 1)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k < arr_size_pre)) (PreH11 : (i = ((arr_size_pre - 1 ) - k ))) (PreH12 : (0 <= i)) (PreH13 : (i < arr_size_pre)) (PreH14 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l_2 )) (PreH28 : (Permutation input_l sorted_l_2 )) (PreH29 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ (INT_MIN <= d) ”
.

Definition by_length_entail_wit_7_10_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d < 1)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k < arr_size_pre)) (PreH11 : (i = ((arr_size_pre - 1 ) - k ))) (PreH12 : (0 <= i)) (PreH13 : (i < arr_size_pre)) (PreH14 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l_2 )) (PreH28 : (Permutation input_l sorted_l_2 )) (PreH29 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_entail_wit_7_11 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d > 9)) (PreH2 : (d >= 1)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (tmp <> 0)) (PreH10 : (0 <= k)) (PreH11 : (k < arr_size_pre)) (PreH12 : (i = ((arr_size_pre - 1 ) - k ))) (PreH13 : (0 <= i)) (PreH14 : (i < arr_size_pre)) (PreH15 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH16 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH17 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH18 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH19 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH20 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH21 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH22 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH23 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH24 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= k)) (PreH27 : (out_size = (Zlength (output_rows_2)))) (PreH28 : (sorted_int_list_by 1 sorted_l_2 )) (PreH29 : (Permutation input_l sorted_l_2 )) (PreH30 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH31 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l_2 )
  **  (PtrArray.seg data 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  EX (output_ptrs: (@list Z))  (sorted_l: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= (k + 1 )) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
) \/
(
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d > 9)) (PreH2 : (d >= 1)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (tmp <> 0)) (PreH10 : (0 <= k)) (PreH11 : (k < arr_size_pre)) (PreH12 : (i = ((arr_size_pre - 1 ) - k ))) (PreH13 : (0 <= i)) (PreH14 : (i < arr_size_pre)) (PreH15 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH16 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH17 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH18 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH19 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH20 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH21 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH22 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH23 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH24 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= k)) (PreH27 : (out_size = (Zlength (output_rows_2)))) (PreH28 : (sorted_int_list_by 1 sorted_l_2 )) (PreH29 : (Permutation input_l sorted_l_2 )) (PreH30 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH31 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ (out_size = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ” 
  &&  “ (d <= INT_MAX) ”
  &&  (digit_literals_heap_105 LitMap )
).

Definition by_length_entail_wit_7_11_split_goal_1 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d > 9)) (PreH2 : (d >= 1)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (tmp <> 0)) (PreH10 : (0 <= k)) (PreH11 : (k < arr_size_pre)) (PreH12 : (i = ((arr_size_pre - 1 ) - k ))) (PreH13 : (0 <= i)) (PreH14 : (i < arr_size_pre)) (PreH15 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH16 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH17 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH18 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH19 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH20 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH21 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH22 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH23 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH24 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= k)) (PreH27 : (out_size = (Zlength (output_rows_2)))) (PreH28 : (sorted_int_list_by 1 sorted_l_2 )) (PreH29 : (Permutation input_l sorted_l_2 )) (PreH30 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH31 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ (out_size = (Zlength ((digit_words_between_105 (sorted_l_2) ((arr_size_pre - (k + 1 ) )) (arr_size_pre))))) ”
.

Definition by_length_entail_wit_7_11_split_goal_2 := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d > 9)) (PreH2 : (d >= 1)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (tmp <> 0)) (PreH10 : (0 <= k)) (PreH11 : (k < arr_size_pre)) (PreH12 : (i = ((arr_size_pre - 1 ) - k ))) (PreH13 : (0 <= i)) (PreH14 : (i < arr_size_pre)) (PreH15 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH16 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH17 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH18 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH19 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH20 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH21 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH22 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH23 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH24 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= k)) (PreH27 : (out_size = (Zlength (output_rows_2)))) (PreH28 : (sorted_int_list_by 1 sorted_l_2 )) (PreH29 : (Permutation input_l sorted_l_2 )) (PreH30 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH31 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  “ (d <= INT_MAX) ”
.

Definition by_length_entail_wit_7_11_split_goal_spatial := 
forall (arr_size_pre: Z) (input_l: (@list Z)) (sorted_l_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d > 9)) (PreH2 : (d >= 1)) (PreH3 : (0 <= arr_size_pre)) (PreH4 : (arr_size_pre < INT_MAX)) (PreH5 : (arr_size_pre = (Zlength (input_l)))) (PreH6 : (problem_105_pre_z input_l )) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (tmp <> 0)) (PreH10 : (0 <= k)) (PreH11 : (k < arr_size_pre)) (PreH12 : (i = ((arr_size_pre - 1 ) - k ))) (PreH13 : (0 <= i)) (PreH14 : (i < arr_size_pre)) (PreH15 : (d = (Znth (i) (sorted_l_2) (0)))) (PreH16 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH17 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH18 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH19 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH20 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH21 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH22 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH23 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH24 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH25 : (0 <= out_size)) (PreH26 : (out_size <= k)) (PreH27 : (out_size = (Zlength (output_rows_2)))) (PreH28 : (sorted_int_list_by 1 sorted_l_2 )) (PreH29 : (Permutation input_l sorted_l_2 )) (PreH30 : (arr_size_pre = (Zlength (sorted_l_2)))) (PreH31 : (output_rows_2 = (digit_words_between_105 (sorted_l_2) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (digit_literals_heap_105 LitMap )
|--
  (digit_literals_heap_105 LitMap )
.

Definition by_length_return_wit_1 := 
(
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_ptrs_2: (@list Z)) (sorted_l: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data_2: Z) (out: Z) (PreH1 : (k >= arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data_2 <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (PtrArray.seg data_2 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 out_size arr_size_pre )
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
forall (arr_size_pre: Z) (input_l: (@list Z)) (output_ptrs_2: (@list Z)) (sorted_l: (@list Z)) (output_rows_2: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data_2: Z) (out: Z) (PreH1 : (k >= arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data_2 <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows_2)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows_2 = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  (PtrArray.seg data_2 0 out_size output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 out_size arr_size_pre )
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
  &&  (PtrArray.seg data_2 0 (Zlength (output_rows)) output_ptrs )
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
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (out_size = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= arr_size_pre)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 i (copy_prefix_105 (input_l) (i)) )
  **  (IntArray.undef_seg tmp i arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i (copy_prefix_105 (input_l) (i)) )
  **  (IntArray.undef_seg tmp i arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (i: Z) (out_size: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (i < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (out_size = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= arr_size_pre)) ,
  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i (copy_prefix_105 (input_l) (i)) )
  **  (IntArray.undef_seg tmp i arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ”
  &&  (((tmp + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg tmp (i + 1 ) arr_size_pre )
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg tmp 0 i (copy_prefix_105 (input_l) (i)) )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_6_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (PreH1 : (0 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (arr_size_pre = (Zlength (input_l)))) (PreH4 : (problem_105_pre_z input_l )) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (out_size = 0)) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (tmp <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ”
.

Definition by_length_partial_solve_wit_6_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (out: Z) (data: Z) (tmp: Z) (out_size: Z) (PreH1 : (0 <= arr_size_pre)) (PreH2 : (arr_size_pre < INT_MAX)) (PreH3 : (arr_size_pre = (Zlength (input_l)))) (PreH4 : (problem_105_pre_z input_l )) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tmp <> 0)) (PreH8 : (out_size = 0)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (tmp <> 0) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre <= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (out_size = 0) ”
  &&  (IntArray.seg tmp 0 arr_size_pre input_l )
  **  (IntArray.undef_seg tmp arr_size_pre arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (PtrArray.undef_full data arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_6 := by_length_partial_solve_wit_6_pure -> by_length_partial_solve_wit_6_aux.

Definition by_length_partial_solve_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_ptrs: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k < arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (k < arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((tmp + (((arr_size_pre - 1 ) - k ) * sizeof(INT) ) )) # Int  |-> (Znth ((arr_size_pre - 1 ) - k ) sorted_l 0))
  **  (IntArray.missing_i tmp ((arr_size_pre - 1 ) - k ) 0 arr_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 1)) (PreH2 : (d <= 9)) (PreH3 : (d >= 1)) (PreH4 : (0 <= arr_size_pre)) (PreH5 : (arr_size_pre < INT_MAX)) (PreH6 : (arr_size_pre = (Zlength (input_l)))) (PreH7 : (problem_105_pre_z input_l )) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tmp <> 0)) (PreH11 : (0 <= k)) (PreH12 : (k < arr_size_pre)) (PreH13 : (i = ((arr_size_pre - 1 ) - k ))) (PreH14 : (0 <= i)) (PreH15 : (i < arr_size_pre)) (PreH16 : (d = (Znth (i) (sorted_l) (0)))) (PreH17 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH18 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH19 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH20 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH21 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH22 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH23 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH24 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH25 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH26 : (0 <= out_size)) (PreH27 : (out_size <= k)) (PreH28 : (out_size = (Zlength (output_rows)))) (PreH29 : (sorted_int_list_by 1 sorted_l )) (PreH30 : (Permutation input_l sorted_l )) (PreH31 : (arr_size_pre = (Zlength (sorted_l)))) (PreH32 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d = 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 2)) (PreH2 : (d <> 1)) (PreH3 : (d <= 9)) (PreH4 : (d >= 1)) (PreH5 : (0 <= arr_size_pre)) (PreH6 : (arr_size_pre < INT_MAX)) (PreH7 : (arr_size_pre = (Zlength (input_l)))) (PreH8 : (problem_105_pre_z input_l )) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (tmp <> 0)) (PreH12 : (0 <= k)) (PreH13 : (k < arr_size_pre)) (PreH14 : (i = ((arr_size_pre - 1 ) - k ))) (PreH15 : (0 <= i)) (PreH16 : (i < arr_size_pre)) (PreH17 : (d = (Znth (i) (sorted_l) (0)))) (PreH18 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH19 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH20 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH21 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH22 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH23 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH24 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH25 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH26 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH27 : (0 <= out_size)) (PreH28 : (out_size <= k)) (PreH29 : (out_size = (Zlength (output_rows)))) (PreH30 : (sorted_int_list_by 1 sorted_l )) (PreH31 : (Permutation input_l sorted_l )) (PreH32 : (arr_size_pre = (Zlength (sorted_l)))) (PreH33 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d = 2) ” 
  &&  “ (d <> 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 3)) (PreH2 : (d <> 2)) (PreH3 : (d <> 1)) (PreH4 : (d <= 9)) (PreH5 : (d >= 1)) (PreH6 : (0 <= arr_size_pre)) (PreH7 : (arr_size_pre < INT_MAX)) (PreH8 : (arr_size_pre = (Zlength (input_l)))) (PreH9 : (problem_105_pre_z input_l )) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (tmp <> 0)) (PreH13 : (0 <= k)) (PreH14 : (k < arr_size_pre)) (PreH15 : (i = ((arr_size_pre - 1 ) - k ))) (PreH16 : (0 <= i)) (PreH17 : (i < arr_size_pre)) (PreH18 : (d = (Znth (i) (sorted_l) (0)))) (PreH19 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH20 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH21 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH22 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH23 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH24 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH25 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH26 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH27 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH28 : (0 <= out_size)) (PreH29 : (out_size <= k)) (PreH30 : (out_size = (Zlength (output_rows)))) (PreH31 : (sorted_int_list_by 1 sorted_l )) (PreH32 : (Permutation input_l sorted_l )) (PreH33 : (arr_size_pre = (Zlength (sorted_l)))) (PreH34 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d = 3) ” 
  &&  “ (d <> 2) ” 
  &&  “ (d <> 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 4)) (PreH2 : (d <> 3)) (PreH3 : (d <> 2)) (PreH4 : (d <> 1)) (PreH5 : (d <= 9)) (PreH6 : (d >= 1)) (PreH7 : (0 <= arr_size_pre)) (PreH8 : (arr_size_pre < INT_MAX)) (PreH9 : (arr_size_pre = (Zlength (input_l)))) (PreH10 : (problem_105_pre_z input_l )) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (tmp <> 0)) (PreH14 : (0 <= k)) (PreH15 : (k < arr_size_pre)) (PreH16 : (i = ((arr_size_pre - 1 ) - k ))) (PreH17 : (0 <= i)) (PreH18 : (i < arr_size_pre)) (PreH19 : (d = (Znth (i) (sorted_l) (0)))) (PreH20 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH21 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH22 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH23 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH24 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH25 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH26 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH27 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH28 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH29 : (0 <= out_size)) (PreH30 : (out_size <= k)) (PreH31 : (out_size = (Zlength (output_rows)))) (PreH32 : (sorted_int_list_by 1 sorted_l )) (PreH33 : (Permutation input_l sorted_l )) (PreH34 : (arr_size_pre = (Zlength (sorted_l)))) (PreH35 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d = 4) ” 
  &&  “ (d <> 3) ” 
  &&  “ (d <> 2) ” 
  &&  “ (d <> 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_12 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 5)) (PreH2 : (d <> 4)) (PreH3 : (d <> 3)) (PreH4 : (d <> 2)) (PreH5 : (d <> 1)) (PreH6 : (d <= 9)) (PreH7 : (d >= 1)) (PreH8 : (0 <= arr_size_pre)) (PreH9 : (arr_size_pre < INT_MAX)) (PreH10 : (arr_size_pre = (Zlength (input_l)))) (PreH11 : (problem_105_pre_z input_l )) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (tmp <> 0)) (PreH15 : (0 <= k)) (PreH16 : (k < arr_size_pre)) (PreH17 : (i = ((arr_size_pre - 1 ) - k ))) (PreH18 : (0 <= i)) (PreH19 : (i < arr_size_pre)) (PreH20 : (d = (Znth (i) (sorted_l) (0)))) (PreH21 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH22 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH23 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH24 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH25 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH26 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH27 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH28 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH29 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH30 : (0 <= out_size)) (PreH31 : (out_size <= k)) (PreH32 : (out_size = (Zlength (output_rows)))) (PreH33 : (sorted_int_list_by 1 sorted_l )) (PreH34 : (Permutation input_l sorted_l )) (PreH35 : (arr_size_pre = (Zlength (sorted_l)))) (PreH36 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d = 5) ” 
  &&  “ (d <> 4) ” 
  &&  “ (d <> 3) ” 
  &&  “ (d <> 2) ” 
  &&  “ (d <> 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_13 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 6)) (PreH2 : (d <> 5)) (PreH3 : (d <> 4)) (PreH4 : (d <> 3)) (PreH5 : (d <> 2)) (PreH6 : (d <> 1)) (PreH7 : (d <= 9)) (PreH8 : (d >= 1)) (PreH9 : (0 <= arr_size_pre)) (PreH10 : (arr_size_pre < INT_MAX)) (PreH11 : (arr_size_pre = (Zlength (input_l)))) (PreH12 : (problem_105_pre_z input_l )) (PreH13 : (out <> 0)) (PreH14 : (data <> 0)) (PreH15 : (tmp <> 0)) (PreH16 : (0 <= k)) (PreH17 : (k < arr_size_pre)) (PreH18 : (i = ((arr_size_pre - 1 ) - k ))) (PreH19 : (0 <= i)) (PreH20 : (i < arr_size_pre)) (PreH21 : (d = (Znth (i) (sorted_l) (0)))) (PreH22 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH23 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH24 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH25 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH26 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH27 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH28 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH29 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH30 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH31 : (0 <= out_size)) (PreH32 : (out_size <= k)) (PreH33 : (out_size = (Zlength (output_rows)))) (PreH34 : (sorted_int_list_by 1 sorted_l )) (PreH35 : (Permutation input_l sorted_l )) (PreH36 : (arr_size_pre = (Zlength (sorted_l)))) (PreH37 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d = 6) ” 
  &&  “ (d <> 5) ” 
  &&  “ (d <> 4) ” 
  &&  “ (d <> 3) ” 
  &&  “ (d <> 2) ” 
  &&  “ (d <> 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_14 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 7)) (PreH2 : (d <> 6)) (PreH3 : (d <> 5)) (PreH4 : (d <> 4)) (PreH5 : (d <> 3)) (PreH6 : (d <> 2)) (PreH7 : (d <> 1)) (PreH8 : (d <= 9)) (PreH9 : (d >= 1)) (PreH10 : (0 <= arr_size_pre)) (PreH11 : (arr_size_pre < INT_MAX)) (PreH12 : (arr_size_pre = (Zlength (input_l)))) (PreH13 : (problem_105_pre_z input_l )) (PreH14 : (out <> 0)) (PreH15 : (data <> 0)) (PreH16 : (tmp <> 0)) (PreH17 : (0 <= k)) (PreH18 : (k < arr_size_pre)) (PreH19 : (i = ((arr_size_pre - 1 ) - k ))) (PreH20 : (0 <= i)) (PreH21 : (i < arr_size_pre)) (PreH22 : (d = (Znth (i) (sorted_l) (0)))) (PreH23 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH24 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH25 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH26 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH27 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH28 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH29 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH30 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH31 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH32 : (0 <= out_size)) (PreH33 : (out_size <= k)) (PreH34 : (out_size = (Zlength (output_rows)))) (PreH35 : (sorted_int_list_by 1 sorted_l )) (PreH36 : (Permutation input_l sorted_l )) (PreH37 : (arr_size_pre = (Zlength (sorted_l)))) (PreH38 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d = 7) ” 
  &&  “ (d <> 6) ” 
  &&  “ (d <> 5) ” 
  &&  “ (d <> 4) ” 
  &&  “ (d <> 3) ” 
  &&  “ (d <> 2) ” 
  &&  “ (d <> 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_15 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d = 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows)))) (PreH36 : (sorted_int_list_by 1 sorted_l )) (PreH37 : (Permutation input_l sorted_l )) (PreH38 : (arr_size_pre = (Zlength (sorted_l)))) (PreH39 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d = 8) ” 
  &&  “ (d <> 7) ” 
  &&  “ (d <> 6) ” 
  &&  “ (d <> 5) ” 
  &&  “ (d <> 4) ” 
  &&  “ (d <> 3) ” 
  &&  “ (d <> 2) ” 
  &&  “ (d <> 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_16 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (tmp: Z) (k: Z) (i: Z) (d: Z) (one: Z) (two: Z) (three: Z) (four: Z) (five: Z) (six: Z) (seven: Z) (eight: Z) (nine: Z) (out_size: Z) (PreH1 : (d <> 8)) (PreH2 : (d <> 7)) (PreH3 : (d <> 6)) (PreH4 : (d <> 5)) (PreH5 : (d <> 4)) (PreH6 : (d <> 3)) (PreH7 : (d <> 2)) (PreH8 : (d <> 1)) (PreH9 : (d <= 9)) (PreH10 : (d >= 1)) (PreH11 : (0 <= arr_size_pre)) (PreH12 : (arr_size_pre < INT_MAX)) (PreH13 : (arr_size_pre = (Zlength (input_l)))) (PreH14 : (problem_105_pre_z input_l )) (PreH15 : (out <> 0)) (PreH16 : (data <> 0)) (PreH17 : (tmp <> 0)) (PreH18 : (0 <= k)) (PreH19 : (k < arr_size_pre)) (PreH20 : (i = ((arr_size_pre - 1 ) - k ))) (PreH21 : (0 <= i)) (PreH22 : (i < arr_size_pre)) (PreH23 : (d = (Znth (i) (sorted_l) (0)))) (PreH24 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH25 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH26 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH27 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH28 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH29 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH30 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH31 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH32 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH33 : (0 <= out_size)) (PreH34 : (out_size <= k)) (PreH35 : (out_size = (Zlength (output_rows)))) (PreH36 : (sorted_int_list_by 1 sorted_l )) (PreH37 : (Permutation input_l sorted_l )) (PreH38 : (arr_size_pre = (Zlength (sorted_l)))) (PreH39 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (d <> 8) ” 
  &&  “ (d <> 7) ” 
  &&  “ (d <> 6) ” 
  &&  “ (d <> 5) ” 
  &&  “ (d <> 4) ” 
  &&  “ (d <> 3) ” 
  &&  “ (d <> 2) ” 
  &&  “ (d <> 1) ” 
  &&  “ (d <= 9) ” 
  &&  “ (d >= 1) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < arr_size_pre) ” 
  &&  “ (i = ((arr_size_pre - 1 ) - k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (d = (Znth (i) (sorted_l) (0))) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (((data + (out_size * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (out_size + 1 ) arr_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_17_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_ptrs: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k >= arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tmp" ) )) # Ptr  |-> tmp)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "one" ) )) # Ptr  |-> one)
  **  ((( &( "two" ) )) # Ptr  |-> two)
  **  ((( &( "three" ) )) # Ptr  |-> three)
  **  ((( &( "four" ) )) # Ptr  |-> four)
  **  ((( &( "five" ) )) # Ptr  |-> five)
  **  ((( &( "six" ) )) # Ptr  |-> six)
  **  ((( &( "seven" ) )) # Ptr  |-> seven)
  **  ((( &( "eight" ) )) # Ptr  |-> eight)
  **  ((( &( "nine" ) )) # Ptr  |-> nine)
  **  ((( &( "out_size" ) )) # Int  |-> out_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (tmp <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ”
.

Definition by_length_partial_solve_wit_17_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (output_ptrs: (@list Z)) (sorted_l: (@list Z)) (output_rows: (@list (@list Z))) (out_size: Z) (nine: Z) (eight: Z) (seven: Z) (six: Z) (five: Z) (four: Z) (three: Z) (two: Z) (one: Z) (d: Z) (i: Z) (k: Z) (tmp: Z) (data: Z) (out: Z) (PreH1 : (k >= arr_size_pre)) (PreH2 : (0 <= arr_size_pre)) (PreH3 : (arr_size_pre < INT_MAX)) (PreH4 : (arr_size_pre = (Zlength (input_l)))) (PreH5 : (problem_105_pre_z input_l )) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tmp <> 0)) (PreH9 : (0 <= k)) (PreH10 : (k <= arr_size_pre)) (PreH11 : (0 <= i)) (PreH12 : (i <= arr_size_pre)) (PreH13 : (INT_MIN <= d)) (PreH14 : (d <= INT_MAX)) (PreH15 : (one = (digit_ptr_105 (LitMap) (1)))) (PreH16 : (two = (digit_ptr_105 (LitMap) (2)))) (PreH17 : (three = (digit_ptr_105 (LitMap) (3)))) (PreH18 : (four = (digit_ptr_105 (LitMap) (4)))) (PreH19 : (five = (digit_ptr_105 (LitMap) (5)))) (PreH20 : (six = (digit_ptr_105 (LitMap) (6)))) (PreH21 : (seven = (digit_ptr_105 (LitMap) (7)))) (PreH22 : (eight = (digit_ptr_105 (LitMap) (8)))) (PreH23 : (nine = (digit_ptr_105 (LitMap) (9)))) (PreH24 : (0 <= out_size)) (PreH25 : (out_size <= k)) (PreH26 : (out_size = (Zlength (output_rows)))) (PreH27 : (sorted_int_list_by 1 sorted_l )) (PreH28 : (Permutation input_l sorted_l )) (PreH29 : (arr_size_pre = (Zlength (sorted_l)))) (PreH30 : (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (IntArray.full tmp arr_size_pre sorted_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
|--
  “ (tmp <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (k >= arr_size_pre) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_105_pre_z input_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tmp <> 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= arr_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (INT_MIN <= d) ” 
  &&  “ (d <= INT_MAX) ” 
  &&  “ (one = (digit_ptr_105 (LitMap) (1))) ” 
  &&  “ (two = (digit_ptr_105 (LitMap) (2))) ” 
  &&  “ (three = (digit_ptr_105 (LitMap) (3))) ” 
  &&  “ (four = (digit_ptr_105 (LitMap) (4))) ” 
  &&  “ (five = (digit_ptr_105 (LitMap) (5))) ” 
  &&  “ (six = (digit_ptr_105 (LitMap) (6))) ” 
  &&  “ (seven = (digit_ptr_105 (LitMap) (7))) ” 
  &&  “ (eight = (digit_ptr_105 (LitMap) (8))) ” 
  &&  “ (nine = (digit_ptr_105 (LitMap) (9))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= k) ” 
  &&  “ (out_size = (Zlength (output_rows))) ” 
  &&  “ (sorted_int_list_by 1 sorted_l ) ” 
  &&  “ (Permutation input_l sorted_l ) ” 
  &&  “ (arr_size_pre = (Zlength (sorted_l))) ” 
  &&  “ (output_rows = (digit_words_between_105 (sorted_l) ((arr_size_pre - k )) (arr_size_pre))) ”
  &&  (IntArray.full tmp arr_size_pre sorted_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  (PtrArray.seg data 0 out_size output_ptrs )
  **  (PtrArray.undef_seg data out_size arr_size_pre )
  **  (digit_literals_heap_105 LitMap )
.

Definition by_length_partial_solve_wit_17 := by_length_partial_solve_wit_17_pure -> by_length_partial_solve_wit_17_aux.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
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
Axiom proof_of_by_length_entail_wit_4 : by_length_entail_wit_4.
Axiom proof_of_by_length_entail_wit_5 : by_length_entail_wit_5.
Axiom proof_of_by_length_entail_wit_6 : by_length_entail_wit_6.
Axiom proof_of_by_length_entail_wit_7_1 : by_length_entail_wit_7_1.
Axiom proof_of_by_length_entail_wit_7_2 : by_length_entail_wit_7_2.
Axiom proof_of_by_length_entail_wit_7_3 : by_length_entail_wit_7_3.
Axiom proof_of_by_length_entail_wit_7_4 : by_length_entail_wit_7_4.
Axiom proof_of_by_length_entail_wit_7_5 : by_length_entail_wit_7_5.
Axiom proof_of_by_length_entail_wit_7_6 : by_length_entail_wit_7_6.
Axiom proof_of_by_length_entail_wit_7_7 : by_length_entail_wit_7_7.
Axiom proof_of_by_length_entail_wit_7_8 : by_length_entail_wit_7_8.
Axiom proof_of_by_length_entail_wit_7_9 : by_length_entail_wit_7_9.
Axiom proof_of_by_length_entail_wit_7_10 : by_length_entail_wit_7_10.
Axiom proof_of_by_length_entail_wit_7_11 : by_length_entail_wit_7_11.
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
