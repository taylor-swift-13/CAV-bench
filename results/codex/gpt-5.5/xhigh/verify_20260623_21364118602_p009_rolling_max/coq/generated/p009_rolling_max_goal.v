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
Require Import p009_rolling_max.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p009_rolling_max -----*)

Definition p009_rolling_max_safety_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size0) ” 
  &&  “ (numbers_size0 < INT_MAX) ” 
  &&  “ (out_size0 = numbers_size0) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ”
  &&  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (2147483648 <> (-9223372036854775808)) ”
.

Definition p009_rolling_max_safety_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size0) ” 
  &&  “ (numbers_size0 < INT_MAX) ” 
  &&  “ (out_size0 = numbers_size0) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ”
  &&  ((( &( "max" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (2147483648 <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= 2147483648) ”
.

Definition p009_rolling_max_safety_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size0) ” 
  &&  “ (numbers_size0 < INT_MAX) ” 
  &&  “ (out_size0 = numbers_size0) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ”
  &&  ((( &( "max" ) )) # Int  |-> (INT_MIN))
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p009_rolling_max_safety_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (IntArray.full out_pre (i + 1 ) (app (out_prefix) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> (Znth i lv 0))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_safety_wit_5 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full out_pre (i + 1 ) (app (out_prefix) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> (Znth i lv 0))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_safety_wit_6 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full out_pre (i + 1 ) (app (out_prefix) ((cons (INT_MIN) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> INT_MIN)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_safety_wit_7 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (IntArray.full out_pre (i + 1 ) (app (out_prefix) ((cons (max) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "max" ) )) # Int  |-> max)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_entail_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size0) ” 
  &&  “ (numbers_size0 < INT_MAX) ” 
  &&  “ (out_size0 = numbers_size0) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ”
  &&  ((( &( "max" ) )) # Int  |-> (INT_MIN))
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  (EX (max: Z)  (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = 0) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (0) (lv)) out_prefix ) ” 
  &&  “ (0 < 0) ” 
  &&  “ (prefix_max_at lv (0 - 1 ) max ) ”
  &&  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre 0 out_prefix )
  **  (IntArray.undef_seg out_pre 0 out_size_pre ))
  ||
  (EX (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = 0) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (0) (lv)) out_prefix ) ” 
  &&  “ (0 = 0) ”
  &&  ((( &( "max" ) )) # Int  |-> INT_MIN)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre 0 out_prefix )
  **  (IntArray.undef_seg out_pre 0 out_size_pre ))
.

Definition p009_rolling_max_entail_wit_2_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max_2: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= max_2) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ (INT_MIN <= max_2) ” 
  &&  “ (max_2 <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix_2 ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max_2 ) ”
  &&  (IntArray.full out_pre (i + 1 ) (app (out_prefix_2) ((cons (max_2) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "max" ) )) # Int  |-> max_2)
|--
  (EX (max: Z)  (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (prefix_max_at lv ((i + 1 ) - 1 ) max ) ”
  &&  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre ))
  ||
  (EX (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ ((i + 1 ) = 0) ”
  &&  ((( &( "max" ) )) # Int  |-> INT_MIN)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre ))
.

Definition p009_rolling_max_entail_wit_2_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix_2: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix_2 ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full out_pre (i + 1 ) (app (out_prefix_2) ((cons (INT_MIN) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
|--
  (EX (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (prefix_max_at lv ((i + 1 ) - 1 ) INT_MIN ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre ))
  ||
  (EX (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ ((i + 1 ) = 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre ))
.

Definition p009_rolling_max_entail_wit_2_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix_2: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix_2 ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full out_pre (i + 1 ) (app (out_prefix_2) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "max" ) )) # Int  |-> (Znth i lv 0))
|--
  (EX (max: Z)  (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (prefix_max_at lv ((i + 1 ) - 1 ) max ) ”
  &&  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre ))
  ||
  (EX (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ ((i + 1 ) = 0) ”
  &&  ((( &( "max" ) )) # Int  |-> INT_MIN)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre ))
.

Definition p009_rolling_max_entail_wit_2_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max_2: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > max_2) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ (INT_MIN <= max_2) ” 
  &&  “ (max_2 <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix_2 ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max_2 ) ”
  &&  (IntArray.full out_pre (i + 1 ) (app (out_prefix_2) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "max" ) )) # Int  |-> (Znth i lv 0))
|--
  (EX (max: Z)  (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (prefix_max_at lv ((i + 1 ) - 1 ) max ) ”
  &&  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre ))
  ||
  (EX (out_prefix: (@list Z)) ,
  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ ((i + 1 ) = 0) ”
  &&  ((( &( "max" ) )) # Int  |-> INT_MIN)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre ))
.

Definition p009_rolling_max_return_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out_pre = out0) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (problem_9_spec lv output_l ) ”
  &&  (IntArray.full numbers0 numbers_size0 lv )
  **  (IntArray.full out0 out_size0 output_l )
.

Definition p009_rolling_max_return_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix: (@list Z)) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (out_pre = out0) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (problem_9_spec lv output_l ) ”
  &&  (IntArray.full numbers0 numbers_size0 lv )
  **  (IntArray.full out0 out_size0 output_l )
.

Definition p009_rolling_max_partial_solve_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix: (@list Z)) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) > INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_5 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
.

Definition p009_rolling_max_partial_solve_wit_6 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) <= INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
.

Definition p009_rolling_max_partial_solve_wit_7 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) > INT_MIN) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= INT_MIN) ” 
  &&  “ (INT_MIN <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (i = 0) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
.

Definition p009_rolling_max_partial_solve_wit_8 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (numbers_pre = numbers0) ” 
  &&  “ (numbers_size_pre = numbers_size0) ” 
  &&  “ (out_pre = out0) ” 
  &&  “ (out_size_pre = out_size0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (numbers_size_pre = (Zlength (lv))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ (0 < i) ” 
  &&  “ (prefix_max_at lv (i - 1 ) max ) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre i out_prefix )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p009_rolling_max_safety_wit_1 : p009_rolling_max_safety_wit_1.
Axiom proof_of_p009_rolling_max_safety_wit_2 : p009_rolling_max_safety_wit_2.
Axiom proof_of_p009_rolling_max_safety_wit_3 : p009_rolling_max_safety_wit_3.
Axiom proof_of_p009_rolling_max_safety_wit_4 : p009_rolling_max_safety_wit_4.
Axiom proof_of_p009_rolling_max_safety_wit_5 : p009_rolling_max_safety_wit_5.
Axiom proof_of_p009_rolling_max_safety_wit_6 : p009_rolling_max_safety_wit_6.
Axiom proof_of_p009_rolling_max_safety_wit_7 : p009_rolling_max_safety_wit_7.
Axiom proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Axiom proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Axiom proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Axiom proof_of_p009_rolling_max_entail_wit_2_3 : p009_rolling_max_entail_wit_2_3.
Axiom proof_of_p009_rolling_max_entail_wit_2_4 : p009_rolling_max_entail_wit_2_4.
Axiom proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Axiom proof_of_p009_rolling_max_return_wit_2 : p009_rolling_max_return_wit_2.
Axiom proof_of_p009_rolling_max_partial_solve_wit_1 : p009_rolling_max_partial_solve_wit_1.
Axiom proof_of_p009_rolling_max_partial_solve_wit_2 : p009_rolling_max_partial_solve_wit_2.
Axiom proof_of_p009_rolling_max_partial_solve_wit_3 : p009_rolling_max_partial_solve_wit_3.
Axiom proof_of_p009_rolling_max_partial_solve_wit_4 : p009_rolling_max_partial_solve_wit_4.
Axiom proof_of_p009_rolling_max_partial_solve_wit_5 : p009_rolling_max_partial_solve_wit_5.
Axiom proof_of_p009_rolling_max_partial_solve_wit_6 : p009_rolling_max_partial_solve_wit_6.
Axiom proof_of_p009_rolling_max_partial_solve_wit_7 : p009_rolling_max_partial_solve_wit_7.
Axiom proof_of_p009_rolling_max_partial_solve_wit_8 : p009_rolling_max_partial_solve_wit_8.

End VC_Correct.
