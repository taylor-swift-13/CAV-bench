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
Require Import p034_unique.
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

(*----- Function contains -----*)

Definition contains_safety_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre = (Zlength (l0))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (IntArray.full a_pre n_pre l0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition contains_safety_wit_2 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i l0 0) = x_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (l0 = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition contains_safety_wit_3 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i l0 0) <> x_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (l0 = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition contains_safety_wit_4 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i >= n_pre) ” 
  &&  “ (l0 = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a_pre n_pre l0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition contains_entail_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre = (Zlength (l0))) ”
  &&  (IntArray.full a_pre n_pre l0 )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l0 = (app (l1) (l2))) ” 
  &&  “ (0 = (Zlength (l1))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
.

Definition contains_entail_wit_2 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) ,
  “ ((Znth i l0 0) <> x_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (l0 = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec l1_2 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
|--
  EX (l1: (@list Z))  (l2: (@list Z)) ,
  “ (l0 = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
.

Definition contains_return_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i >= n_pre) ” 
  &&  “ (l0 = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
|--
  “ (contains_spec l0 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
.

Definition contains_return_wit_2 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ ((Znth i l0 0) = x_pre) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (l0 = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
|--
  “ (contains_spec l0 x_pre 1 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
.

Definition contains_partial_solve_wit_1 := 
forall (x_pre: Z) (n_pre: Z) (a_pre: Z) (l0: (@list Z)) (i: Z) (l1: (@list Z)) (l2: (@list Z)) ,
  “ (i < n_pre) ” 
  &&  “ (l0 = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  (IntArray.full a_pre n_pre l0 )
|--
  “ (i < n_pre) ” 
  &&  “ (l0 = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (contains_spec l1 x_pre 0 ) ”
  &&  (((a_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l0 0))
  **  (IntArray.missing_i a_pre i 0 n_pre l0 )
.

(*----- Function p034_unique -----*)

Definition p034_unique_safety_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p034_unique_safety_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p034_unique_safety_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p034_unique_safety_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (contains_spec out_l (Znth i lv 0) retval ) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (IntArray.full data (output_size + 1 ) (app (out_l) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition p034_unique_safety_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (contains_spec out_l (Znth i lv 0) retval ) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (IntArray.full data (output_size + 1 ) (app (out_l) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  ((( &( "in_output" ) )) # Int  |-> retval)
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p034_unique_safety_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (contains_spec out_l (Znth i lv 0) retval ) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (IntArray.full data output_size out_l )
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p034_unique_safety_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (contains_spec out_l (Znth i lv 0) retval ) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (IntArray.full data (output_size + 1 ) (app (out_l) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p034_unique_safety_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (suffix_l: (@list Z)) (raw_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (out_size: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (raw_l = (app (out_l) (suffix_l))) ” 
  &&  “ ((Zlength (raw_l)) = l_size_pre) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec lv x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec lv x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data l_size_pre raw_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p034_unique_entail_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre lv )
|--
  EX (out_l: (@list Z))  (l1: (@list Z))  (l2: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (out_data = retval_2) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (0 = (Zlength (l1))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 = (Zlength (out_l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full retval_2 0 out_l )
  **  (IntArray.undef_seg retval_2 0 l_size_pre )
.

Definition p034_unique_entail_wit_2_1 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l_2: (@list Z)) (output_size: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) (out_size_2: Z) (out_data_2: Z) (data: Z) (out: Z) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (contains_spec out_l_2 (Znth i lv 0) retval ) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data_2 = data) ” 
  &&  “ (out_size_2 = 0) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l_2 x0 1 ) -> (contains_spec l1_2 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1_2 x0_2 1 ) -> (contains_spec out_l_2 x0_2 1 )) ” 
  &&  “ (NoDup out_l_2 ) ”
  &&  (IntArray.full data (output_size + 1 ) (app (out_l_2) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
|--
  EX (out_l: (@list Z))  (l1: (@list Z))  (l2: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ ((output_size + 1 ) = (Zlength (out_l))) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data (output_size + 1 ) out_l )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
.

Definition p034_unique_entail_wit_2_2 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l_2: (@list Z)) (output_size: Z) (i: Z) (l1_2: (@list Z)) (l2_2: (@list Z)) (out_size_2: Z) (out_data_2: Z) (data: Z) (out: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (contains_spec out_l_2 (Znth i lv 0) retval ) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data_2 = data) ” 
  &&  “ (out_size_2 = 0) ” 
  &&  “ (lv = (app (l1_2) (l2_2))) ” 
  &&  “ (i = (Zlength (l1_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l_2 x0 1 ) -> (contains_spec l1_2 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1_2 x0_2 1 ) -> (contains_spec out_l_2 x0_2 1 )) ” 
  &&  “ (NoDup out_l_2 ) ”
  &&  (IntArray.full data output_size out_l_2 )
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  EX (out_l: (@list Z))  (l1: (@list Z))  (l2: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ ((i + 1 ) = (Zlength (l1))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data output_size out_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
.

Definition p034_unique_entail_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l_2: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size_2: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (i >= l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data_2 = data) ” 
  &&  “ (out_size_2 = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0_3: Z) , ((contains_spec out_l_2 x0_3 1 ) -> (contains_spec l1 x0_3 1 )) ” 
  &&  “ forall (x0_4: Z) , ((contains_spec l1 x0_4 1 ) -> (contains_spec out_l_2 x0_4 1 )) ” 
  &&  “ (NoDup out_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data output_size out_l_2 )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  EX (suffix_l: (@list Z))  (raw_l: (@list Z))  (out_l: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (raw_l = (app (out_l) (suffix_l))) ” 
  &&  “ ((Zlength (raw_l)) = l_size_pre) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec lv x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec lv x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data l_size_pre raw_l )
.

Definition p034_unique_return_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l_2: (@list Z)) (suffix_l: (@list Z)) (raw_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (out_size: Z) (i: Z) (output_size: Z) (out_l_3: (@list Z)) ,
  “ (sort_int_array_spec raw_l output_size 1 out_l_3 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l_2))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (raw_l = (app (out_l_2) (suffix_l))) ” 
  &&  “ ((Zlength (raw_l)) = l_size_pre) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l_2 x0 1 ) -> (contains_spec lv x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec lv x0_2 1 ) -> (contains_spec out_l_2 x0_2 1 )) ” 
  &&  “ (NoDup out_l_2 ) ”
  &&  (IntArray.full data l_size_pre out_l_3 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full l_pre l_size_pre lv )
|--
  EX (out_l: (@list Z))  (retval_size: Z)  (data0: Z) ,
  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (0 <= retval_size) ” 
  &&  “ (retval_size <= l_size_pre) ” 
  &&  “ (retval_size = (Zlength (out_l))) ” 
  &&  “ (p034_unique_spec lv out_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data0 retval_size out_l )
  **  (IntArray.undef_seg data0 retval_size l_size_pre )
.

Definition p034_unique_partial_solve_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  (IntArray.full l_pre l_size_pre lv )
|--
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  (IntArray.full l_pre l_size_pre lv )
.

Definition p034_unique_partial_solve_wit_2_pure := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre lv )
|--
  “ (l_size_pre >= 0) ” 
  &&  “ (l_size_pre < INT_MAX) ”
.

Definition p034_unique_partial_solve_wit_2_aux := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre lv )
|--
  “ (l_size_pre >= 0) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (l_size_pre = (Zlength (lv))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre lv )
.

Definition p034_unique_partial_solve_wit_2 := p034_unique_partial_solve_wit_2_pure -> p034_unique_partial_solve_wit_2_aux.

Definition p034_unique_partial_solve_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data output_size out_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (((l_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre lv )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full data output_size out_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
.

Definition p034_unique_partial_solve_wit_4_pure := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((( &( "in_output" ) )) # Int  |->_)
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((( &( "current" ) )) # Int  |-> (Znth i lv 0))
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntArray.full data output_size out_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (out_l))) ”
.

Definition p034_unique_partial_solve_wit_4_aux := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (IntArray.full l_pre l_size_pre lv )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full data output_size out_l )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (IntArray.full data output_size out_l )
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.undef_seg data output_size l_size_pre )
.

Definition p034_unique_partial_solve_wit_4 := p034_unique_partial_solve_wit_4_pure -> p034_unique_partial_solve_wit_4_aux.

Definition p034_unique_partial_solve_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (output_size: Z) (i: Z) (l1: (@list Z)) (l2: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) (retval: Z) ,
  “ (retval = 0) ” 
  &&  “ (contains_spec out_l (Znth i lv 0) retval ) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (IntArray.full data output_size out_l )
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (retval = 0) ” 
  &&  “ (contains_spec out_l (Znth i lv 0) retval ) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (lv = (app (l1) (l2))) ” 
  &&  “ (i = (Zlength (l1))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec l1 x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec l1 x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (((data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full data output_size out_l )
  **  (IntArray.full l_pre l_size_pre lv )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
.

Definition p034_unique_partial_solve_wit_6_pure := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (suffix_l: (@list Z)) (raw_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (out_size: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (raw_l = (app (out_l) (suffix_l))) ” 
  &&  “ ((Zlength (raw_l)) = l_size_pre) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec lv x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec lv x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data l_size_pre raw_l )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ ((Zlength (raw_l)) = l_size_pre) ”
.

Definition p034_unique_partial_solve_wit_6_aux := 
forall (l_size_pre: Z) (l_pre: Z) (lv: (@list Z)) (out_l: (@list Z)) (suffix_l: (@list Z)) (raw_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (out_size: Z) (i: Z) (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (raw_l = (app (out_l) (suffix_l))) ” 
  &&  “ ((Zlength (raw_l)) = l_size_pre) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec lv x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec lv x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full l_pre l_size_pre lv )
  **  (IntArray.full data l_size_pre raw_l )
|--
  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ ((Zlength (raw_l)) = l_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = 0) ” 
  &&  “ (i = l_size_pre) ” 
  &&  “ (output_size = (Zlength (out_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= l_size_pre) ” 
  &&  “ (raw_l = (app (out_l) (suffix_l))) ” 
  &&  “ ((Zlength (raw_l)) = l_size_pre) ” 
  &&  “ forall (x0: Z) , ((contains_spec out_l x0 1 ) -> (contains_spec lv x0 1 )) ” 
  &&  “ forall (x0_2: Z) , ((contains_spec lv x0_2 1 ) -> (contains_spec out_l x0_2 1 )) ” 
  &&  “ (NoDup out_l ) ”
  &&  (IntArray.full data l_size_pre raw_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.full l_pre l_size_pre lv )
.

Definition p034_unique_partial_solve_wit_6 := p034_unique_partial_solve_wit_6_pure -> p034_unique_partial_solve_wit_6_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_contains_safety_wit_1 : contains_safety_wit_1.
Axiom proof_of_contains_safety_wit_2 : contains_safety_wit_2.
Axiom proof_of_contains_safety_wit_3 : contains_safety_wit_3.
Axiom proof_of_contains_safety_wit_4 : contains_safety_wit_4.
Axiom proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Axiom proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Axiom proof_of_contains_return_wit_1 : contains_return_wit_1.
Axiom proof_of_contains_return_wit_2 : contains_return_wit_2.
Axiom proof_of_contains_partial_solve_wit_1 : contains_partial_solve_wit_1.
Axiom proof_of_p034_unique_safety_wit_1 : p034_unique_safety_wit_1.
Axiom proof_of_p034_unique_safety_wit_2 : p034_unique_safety_wit_2.
Axiom proof_of_p034_unique_safety_wit_3 : p034_unique_safety_wit_3.
Axiom proof_of_p034_unique_safety_wit_4 : p034_unique_safety_wit_4.
Axiom proof_of_p034_unique_safety_wit_5 : p034_unique_safety_wit_5.
Axiom proof_of_p034_unique_safety_wit_6 : p034_unique_safety_wit_6.
Axiom proof_of_p034_unique_safety_wit_7 : p034_unique_safety_wit_7.
Axiom proof_of_p034_unique_safety_wit_8 : p034_unique_safety_wit_8.
Axiom proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Axiom proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Axiom proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Axiom proof_of_p034_unique_entail_wit_3 : p034_unique_entail_wit_3.
Axiom proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Axiom proof_of_p034_unique_partial_solve_wit_1 : p034_unique_partial_solve_wit_1.
Axiom proof_of_p034_unique_partial_solve_wit_2_pure : p034_unique_partial_solve_wit_2_pure.
Axiom proof_of_p034_unique_partial_solve_wit_2 : p034_unique_partial_solve_wit_2.
Axiom proof_of_p034_unique_partial_solve_wit_3 : p034_unique_partial_solve_wit_3.
Axiom proof_of_p034_unique_partial_solve_wit_4_pure : p034_unique_partial_solve_wit_4_pure.
Axiom proof_of_p034_unique_partial_solve_wit_4 : p034_unique_partial_solve_wit_4.
Axiom proof_of_p034_unique_partial_solve_wit_5 : p034_unique_partial_solve_wit_5.
Axiom proof_of_p034_unique_partial_solve_wit_6_pure : p034_unique_partial_solve_wit_6_pure.
Axiom proof_of_p034_unique_partial_solve_wit_6 : p034_unique_partial_solve_wit_6.

End VC_Correct.
