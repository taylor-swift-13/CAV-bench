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
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p128_prod_signs -----*)

Definition p128_prod_signs_safety_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (arr_size_pre = 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (32768 <> (INT_MIN)) ”
.

Definition p128_prod_signs_safety_wit_3 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (arr_size_pre = 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (32768 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32768) ”
.

Definition p128_prod_signs_safety_wit_4 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_5 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "prods" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p128_prod_signs_safety_wit_6 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "prods" ) )) # Int  |-> 1)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size_pre)
  **  ((( &( "arr" ) )) # Ptr  |-> arr_pre)
  **  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_7 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr0 size0 lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "prods" ) )) # Int  |-> prods)
|--
  “ ((sum + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + retval )) ”
.

Definition p128_prod_signs_safety_wit_8 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr0 size0 lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> prods)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_9 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) = 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr0 size0 lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> prods)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_10 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) <> 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr0 size0 lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> prods)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_11 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) = 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr0 size0 lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> 0)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p128_prod_signs_safety_wit_12 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) < 0) ” 
  &&  “ ((Znth i lv 0) = 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr0 size0 lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> 0)
|--
  “ False ”
.

Definition p128_prod_signs_safety_wit_13 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) < 0) ” 
  &&  “ ((Znth i lv 0) <> 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "mag" ) )) # Int  |-> retval)
  **  (IntArray.full arr0 size0 lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> prods)
|--
  “ (prods <> (INT_MIN)) ”
.

Definition p128_prod_signs_safety_wit_14 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) >= 0) ” 
  &&  “ ((Znth i lv 0) = 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_15 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) >= 0) ” 
  &&  “ ((Znth i lv 0) <> 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> prods)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_16 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) < 0) ” 
  &&  “ ((Znth i lv 0) <> 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + retval ))
  **  ((( &( "prods" ) )) # Int  |-> (-prods))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p128_prod_signs_safety_wit_17 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) ,
  “ (i >= size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "prods" ) )) # Int  |-> prods)
  **  (IntArray.full arr0 size0 lv )
|--
  “ ((sum * prods ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum * prods )) ”
.

Definition p128_prod_signs_entail_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
|--
  EX (next_abs: Z) ,
  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ ((-1) <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 = (he_sum_abs ((sublist (0) (0) (lv))))) ” 
  &&  “ (1 = (he_sign_product ((sublist (0) (0) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (0) (lv) (0))) ” 
  &&  “ ((Znth (0) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (0) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (0 + next_abs )) ” 
  &&  “ ((0 + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
.

Definition p128_prod_signs_entail_wit_2_1 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs_2: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) < 0) ” 
  &&  “ ((Znth i lv 0) <> 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs_2 ) ” 
  &&  “ (0 <= (sum + next_abs_2 )) ” 
  &&  “ ((sum + next_abs_2 ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
|--
  EX (next_abs: Z) ,
  “ (size0 <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= size0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ” 
  &&  “ ((-1) <= (-prods)) ” 
  &&  “ ((-prods) <= 1) ” 
  &&  “ ((sum + retval ) = (he_sum_abs ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((-prods) = (he_sign_product ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (INT_MIN < (Znth ((i + 1 )) (lv) (0))) ” 
  &&  “ ((Znth ((i + 1 )) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth ((i + 1 )) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= ((sum + retval ) + next_abs )) ” 
  &&  “ (((sum + retval ) + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
.

Definition p128_prod_signs_entail_wit_2_2 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs_2: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) >= 0) ” 
  &&  “ ((Znth i lv 0) <> 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs_2 ) ” 
  &&  “ (0 <= (sum + next_abs_2 )) ” 
  &&  “ ((sum + next_abs_2 ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
|--
  EX (next_abs: Z) ,
  “ (size0 <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= size0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ ((sum + retval ) = (he_sum_abs ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (INT_MIN < (Znth ((i + 1 )) (lv) (0))) ” 
  &&  “ ((Znth ((i + 1 )) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth ((i + 1 )) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= ((sum + retval ) + next_abs )) ” 
  &&  “ (((sum + retval ) + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
.

Definition p128_prod_signs_entail_wit_2_3 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs_2: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) (retval: Z) ,
  “ ((Znth i lv 0) >= 0) ” 
  &&  “ ((Znth i lv 0) = 0) ” 
  &&  “ (he_abs_spec (Znth i lv 0) retval ) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs_2 ) ” 
  &&  “ (0 <= (sum + next_abs_2 )) ” 
  &&  “ ((sum + next_abs_2 ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
|--
  EX (next_abs: Z) ,
  “ (size0 <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= size0) ” 
  &&  “ (0 <= (sum + retval )) ” 
  &&  “ ((sum + retval ) <= INT_MAX) ” 
  &&  “ ((-1) <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ ((sum + retval ) = (he_sum_abs ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (0 = (he_sign_product ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (INT_MIN < (Znth ((i + 1 )) (lv) (0))) ” 
  &&  “ ((Znth ((i + 1 )) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth ((i + 1 )) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= ((sum + retval ) + next_abs )) ” 
  &&  “ (((sum + retval ) + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
.

Definition p128_prod_signs_return_wit_1 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) ,
  “ (i >= size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
|--
  “ (problem_128_spec lv (sum * prods ) ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
.

Definition p128_prod_signs_return_wit_2 := 
forall (arr_size_pre: Z) (arr_pre: Z) (lv: (@list Z)) ,
  “ (arr_size_pre = 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
|--
  “ (problem_128_spec lv (-32768) ) ”
  &&  (IntArray.full arr_pre arr_size_pre lv )
.

Definition p128_prod_signs_partial_solve_wit_1 := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) ,
  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
|--
  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (((arr0 + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i arr0 i 0 size0 lv )
.

Definition p128_prod_signs_partial_solve_wit_2_pure := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) ,
  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  ((( &( "mag" ) )) # Int  |->_)
  **  (IntArray.full arr0 size0 lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr0)
  **  ((( &( "arr_size" ) )) # Int  |-> size0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "prods" ) )) # Int  |-> prods)
|--
  “ ((Znth i lv 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i lv 0)) ”
.

Definition p128_prod_signs_partial_solve_wit_2_aux := 
forall (arr_size_pre: Z) (lv: (@list Z)) (next_abs: Z) (prods: Z) (sum: Z) (i: Z) (size0: Z) (arr0: Z) ,
  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
|--
  “ ((Znth i lv 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i lv 0)) ” 
  &&  “ (i < size0) ” 
  &&  “ (size0 <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size0) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= INT_MAX) ” 
  &&  “ ((-1) <= prods) ” 
  &&  “ (prods <= 1) ” 
  &&  “ (sum = (he_sum_abs ((sublist (0) (i) (lv))))) ” 
  &&  “ (prods = (he_sign_product ((sublist (0) (i) (lv))))) ” 
  &&  “ (INT_MIN < (Znth (i) (lv) (0))) ” 
  &&  “ ((Znth (i) (lv) (0)) <= INT_MAX) ” 
  &&  “ (he_abs_spec (Znth (i) (lv) (0)) next_abs ) ” 
  &&  “ (0 <= (sum + next_abs )) ” 
  &&  “ ((sum + next_abs ) <= INT_MAX) ” 
  &&  “ (arr_size_pre <> 0) ” 
  &&  “ (0 <= arr_size_pre) ” 
  &&  “ (arr_size_pre < INT_MAX) ” 
  &&  “ (problem_128_pre lv ) ”
  &&  (IntArray.full arr0 size0 lv )
.

Definition p128_prod_signs_partial_solve_wit_2 := p128_prod_signs_partial_solve_wit_2_pure -> p128_prod_signs_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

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
Axiom proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Axiom proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Axiom proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Axiom proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Axiom proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Axiom proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Axiom proof_of_p128_prod_signs_partial_solve_wit_1 : p128_prod_signs_partial_solve_wit_1.
Axiom proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Axiom proof_of_p128_prod_signs_partial_solve_wit_2 : p128_prod_signs_partial_solve_wit_2.

End VC_Correct.
