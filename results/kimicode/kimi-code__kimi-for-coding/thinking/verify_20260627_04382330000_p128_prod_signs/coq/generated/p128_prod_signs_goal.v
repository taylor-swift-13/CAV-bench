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
Require Import p128_prod_signs.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function abs -----*)

Definition abs_safety_wit_1 := 
forall (x_pre: Z) ,
  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 := 
forall (x_pre: Z) ,
  “ (x_pre < 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (x_pre <> (INT_MIN)) ”
.

Definition abs_return_wit_1 := 
forall (x_pre: Z) ,
  “ (x_pre >= 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  emp
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
.

Definition abs_return_wit_2 := 
forall (x_pre: Z) ,
  “ (x_pre < 0) ” 
  &&  “ (INT_MIN < x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ”
  &&  emp
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
.

(*----- Function p128_prod_signs -----*)

Definition p128_prod_signs_safety_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_128_pre input_l ) ” 
  &&  “ (prod_signs_int_range input_l ) ”
  &&  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (arr_size_pre = 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_128_pre input_l ) ” 
  &&  “ (prod_signs_int_range input_l ) ”
  &&  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (32768 <> (INT_MIN)) ”
.

Definition p128_prod_signs_safety_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (arr_size_pre = 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_128_pre input_l ) ” 
  &&  “ (prod_signs_int_range input_l ) ”
  &&  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (32768 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32768) ”
.

Definition p128_prod_signs_safety_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_128_pre input_l ) ” 
  &&  “ (prod_signs_int_range input_l ) ”
  &&  ((( &( "prods" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p128_prod_signs_safety_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_128_pre input_l ) ” 
  &&  “ (prod_signs_int_range input_l ) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_128_pre input_l ) ” 
  &&  “ (prod_signs_int_range input_l ) ”
  &&  ((( &( "prods" ) )) # Int  |-> 1)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((sum + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + retval )) ”
.

Definition p128_prod_signs_safety_wit_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((sum + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + retval )) ”
.

Definition p128_prod_signs_safety_wit_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((sum + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + retval )) ”
.

Definition p128_prod_signs_safety_wit_10 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_11 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_12 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_13 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_14 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_15 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_16 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_17 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_18 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_19 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_20 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_21 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_22 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ False ”
.

Definition p128_prod_signs_safety_wit_23 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ False ”
.

Definition p128_prod_signs_safety_wit_24 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ False ”
.

Definition p128_prod_signs_safety_wit_25 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (prods <> (INT_MIN)) ”
.

Definition p128_prod_signs_safety_wit_26 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (prods <> (INT_MIN)) ”
.

Definition p128_prod_signs_safety_wit_27 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ (prods <> (INT_MIN)) ”
.

Definition p128_prod_signs_safety_wit_28 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_29 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_30 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_31 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_32 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_33 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_34 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> (-prods))
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_35 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> (-prods))
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_36 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> (-prods))
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_37 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((sum * prods ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum * prods )) ”
.

Definition p128_prod_signs_safety_wit_38 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((sum * prods ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum * prods )) ”
.

Definition p128_prod_signs_safety_wit_39 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((sum * prods ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum * prods )) ”
.

Definition p128_prod_signs_entail_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_128_pre input_l ) ” 
  &&  “ (prod_signs_int_range input_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix 0 input_l 0 1 ) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix 0 input_l 0 1 ) ” 
  &&  “ (1 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix 0 input_l 0 1 ) ” 
  &&  “ (1 = (-1)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) < 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) (-prods) ) ” 
  &&  “ ((-prods) = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) <> 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_7 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_8 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_entail_wit_2_9 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) (retval: Z) ,
  “ ((Znth i input_l 0) >= 0) ” 
  &&  “ ((Znth i input_l 0) = 0) ” 
  &&  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
  ||
  (“ (arr_size_pre <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix (i + 1 ) input_l (sum + retval ) 0 ) ” 
  &&  “ (0 = (-1)) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l ))
.

Definition p128_prod_signs_return_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (problem_128_spec input_l (sum * prods ) ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p128_prod_signs_return_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (problem_128_spec input_l (sum * prods ) ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p128_prod_signs_return_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i >= arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (problem_128_spec input_l (sum * prods ) ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p128_prod_signs_return_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) ,
  “ (arr_size_pre = 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_128_pre input_l ) ” 
  &&  “ (prod_signs_int_range input_l ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (problem_128_spec input_l (-32768) ) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p128_prod_signs_partial_solve_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
.

Definition p128_prod_signs_partial_solve_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
.

Definition p128_prod_signs_partial_solve_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (((arr_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i arr_pre i 0 arr_size_pre input_l )
.

Definition p128_prod_signs_partial_solve_wit_4_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |->_)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ”
.

Definition p128_prod_signs_partial_solve_wit_4_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 1) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p128_prod_signs_partial_solve_wit_4 := p128_prod_signs_partial_solve_wit_4_pure -> p128_prod_signs_partial_solve_wit_4_aux.

Definition p128_prod_signs_partial_solve_wit_5_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |->_)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ”
.

Definition p128_prod_signs_partial_solve_wit_5_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = 0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p128_prod_signs_partial_solve_wit_5 := p128_prod_signs_partial_solve_wit_5_pure -> p128_prod_signs_partial_solve_wit_5_aux.

Definition p128_prod_signs_partial_solve_wit_6_pure := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  ((( &( "mag" ) )) # Int  |->_)
  **  (IntArray.full arr_pre arr_size_pre input_l )
  **  ((( &( "current" ) )) # Int  |-> (Znth i input_l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ”
.

Definition p128_prod_signs_partial_solve_wit_6_aux := 
forall (arr_size_pre: Z) (arr_pre: Z) (input_l: (@list Z)) (sum: Z) (prods: Z) (i: Z) ,
  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ” 
  &&  “ (i < arr_size_pre) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= arr_size_pre) ” 
  &&  “ (arr_size_pre = (Zlength (input_l))) ” 
  &&  “ (prod_signs_int_range input_l ) ” 
  &&  “ (prod_signs_prefix i input_l sum prods ) ” 
  &&  “ (prods = (-1)) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ”
  &&  (IntArray.full arr_pre arr_size_pre input_l )
.

Definition p128_prod_signs_partial_solve_wit_6 := p128_prod_signs_partial_solve_wit_6_pure -> p128_prod_signs_partial_solve_wit_6_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_p128_prod_signs_safety_wit_1 : p128_prod_signs_safety_wit_1.
Axiom proof_of_p128_prod_signs_safety_wit_2 : p128_prod_signs_safety_wit_2.
Axiom proof_of_p128_prod_signs_safety_wit_3 : p128_prod_signs_safety_wit_3.
Axiom proof_of_p128_prod_signs_safety_wit_4 : p128_prod_signs_safety_wit_4.
Axiom proof_of_p128_prod_signs_safety_wit_5 : p128_prod_signs_safety_wit_5.
Axiom proof_of_p128_prod_signs_safety_wit_6 : p128_prod_signs_safety_wit_6.
Axiom proof_of_p128_prod_signs_safety_wit_7 : p128_prod_signs_safety_wit_7.
Axiom proof_of_p128_prod_signs_safety_wit_8 : p128_prod_signs_safety_wit_8.
Axiom proof_of_p128_prod_signs_safety_wit_9 : p128_prod_signs_safety_wit_9.
Axiom proof_of_p128_prod_signs_safety_wit_10 : p128_prod_signs_safety_wit_10.
Axiom proof_of_p128_prod_signs_safety_wit_11 : p128_prod_signs_safety_wit_11.
Axiom proof_of_p128_prod_signs_safety_wit_12 : p128_prod_signs_safety_wit_12.
Axiom proof_of_p128_prod_signs_safety_wit_13 : p128_prod_signs_safety_wit_13.
Axiom proof_of_p128_prod_signs_safety_wit_14 : p128_prod_signs_safety_wit_14.
Axiom proof_of_p128_prod_signs_safety_wit_15 : p128_prod_signs_safety_wit_15.
Axiom proof_of_p128_prod_signs_safety_wit_16 : p128_prod_signs_safety_wit_16.
Axiom proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Axiom proof_of_p128_prod_signs_safety_wit_18 : p128_prod_signs_safety_wit_18.
Axiom proof_of_p128_prod_signs_safety_wit_19 : p128_prod_signs_safety_wit_19.
Axiom proof_of_p128_prod_signs_safety_wit_20 : p128_prod_signs_safety_wit_20.
Axiom proof_of_p128_prod_signs_safety_wit_21 : p128_prod_signs_safety_wit_21.
Axiom proof_of_p128_prod_signs_safety_wit_22 : p128_prod_signs_safety_wit_22.
Axiom proof_of_p128_prod_signs_safety_wit_23 : p128_prod_signs_safety_wit_23.
Axiom proof_of_p128_prod_signs_safety_wit_24 : p128_prod_signs_safety_wit_24.
Axiom proof_of_p128_prod_signs_safety_wit_25 : p128_prod_signs_safety_wit_25.
Axiom proof_of_p128_prod_signs_safety_wit_26 : p128_prod_signs_safety_wit_26.
Axiom proof_of_p128_prod_signs_safety_wit_27 : p128_prod_signs_safety_wit_27.
Axiom proof_of_p128_prod_signs_safety_wit_28 : p128_prod_signs_safety_wit_28.
Axiom proof_of_p128_prod_signs_safety_wit_29 : p128_prod_signs_safety_wit_29.
Axiom proof_of_p128_prod_signs_safety_wit_30 : p128_prod_signs_safety_wit_30.
Axiom proof_of_p128_prod_signs_safety_wit_31 : p128_prod_signs_safety_wit_31.
Axiom proof_of_p128_prod_signs_safety_wit_32 : p128_prod_signs_safety_wit_32.
Axiom proof_of_p128_prod_signs_safety_wit_33 : p128_prod_signs_safety_wit_33.
Axiom proof_of_p128_prod_signs_safety_wit_34 : p128_prod_signs_safety_wit_34.
Axiom proof_of_p128_prod_signs_safety_wit_35 : p128_prod_signs_safety_wit_35.
Axiom proof_of_p128_prod_signs_safety_wit_36 : p128_prod_signs_safety_wit_36.
Axiom proof_of_p128_prod_signs_safety_wit_37 : p128_prod_signs_safety_wit_37.
Axiom proof_of_p128_prod_signs_safety_wit_38 : p128_prod_signs_safety_wit_38.
Axiom proof_of_p128_prod_signs_safety_wit_39 : p128_prod_signs_safety_wit_39.
Axiom proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Axiom proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Axiom proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Axiom proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Axiom proof_of_p128_prod_signs_entail_wit_2_4 : p128_prod_signs_entail_wit_2_4.
Axiom proof_of_p128_prod_signs_entail_wit_2_5 : p128_prod_signs_entail_wit_2_5.
Axiom proof_of_p128_prod_signs_entail_wit_2_6 : p128_prod_signs_entail_wit_2_6.
Axiom proof_of_p128_prod_signs_entail_wit_2_7 : p128_prod_signs_entail_wit_2_7.
Axiom proof_of_p128_prod_signs_entail_wit_2_8 : p128_prod_signs_entail_wit_2_8.
Axiom proof_of_p128_prod_signs_entail_wit_2_9 : p128_prod_signs_entail_wit_2_9.
Axiom proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Axiom proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Axiom proof_of_p128_prod_signs_return_wit_3 : p128_prod_signs_return_wit_3.
Axiom proof_of_p128_prod_signs_return_wit_4 : p128_prod_signs_return_wit_4.
Axiom proof_of_p128_prod_signs_partial_solve_wit_1 : p128_prod_signs_partial_solve_wit_1.
Axiom proof_of_p128_prod_signs_partial_solve_wit_2 : p128_prod_signs_partial_solve_wit_2.
Axiom proof_of_p128_prod_signs_partial_solve_wit_3 : p128_prod_signs_partial_solve_wit_3.
Axiom proof_of_p128_prod_signs_partial_solve_wit_4_pure : p128_prod_signs_partial_solve_wit_4_pure.
Axiom proof_of_p128_prod_signs_partial_solve_wit_4 : p128_prod_signs_partial_solve_wit_4.
Axiom proof_of_p128_prod_signs_partial_solve_wit_5_pure : p128_prod_signs_partial_solve_wit_5_pure.
Axiom proof_of_p128_prod_signs_partial_solve_wit_5 : p128_prod_signs_partial_solve_wit_5.
Axiom proof_of_p128_prod_signs_partial_solve_wit_6_pure : p128_prod_signs_partial_solve_wit_6_pure.
Axiom proof_of_p128_prod_signs_partial_solve_wit_6 : p128_prod_signs_partial_solve_wit_6.

End VC_Correct.
