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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (app (out_prefix) ((cons ((Znth i lv 0)) (nil)))) )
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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (app (out_prefix) ((cons (max) (nil)))) )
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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = 0) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (0) (lv)) out_prefix ) ” 
  &&  “ ((0 = 0) -> ((INT_MIN) = (INT_MIN))) ” 
  &&  “ ((0 < 0) -> ((INT_MIN) = (Znth (0 - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= (INT_MIN)) ” 
  &&  “ ((INT_MIN) <= INT_MAX) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 0 out_prefix )
  **  (IntArray.undef_seg out_pre 0 out_size_pre )
.

Definition p009_rolling_max_entail_wit_2_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix_2 ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix_2 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (app (out_prefix_2) ((cons (max) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ (((i + 1 ) = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < (i + 1 )) -> (max = (Znth ((i + 1 ) - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
.

Definition p009_rolling_max_entail_wit_2_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix_2 ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix_2 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.seg out_pre 0 (i + 1 ) (app (out_prefix_2) ((cons ((Znth i lv 0)) (nil)))) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) ((i + 1 )) (lv)) out_prefix ) ” 
  &&  “ (((i + 1 ) = 0) -> ((Znth i lv 0) = (INT_MIN))) ” 
  &&  “ ((0 < (i + 1 )) -> ((Znth i lv 0) = (Znth ((i + 1 ) - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= (Znth i lv 0)) ” 
  &&  “ ((Znth i lv 0) <= INT_MAX) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 (i + 1 ) out_prefix )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
.

Definition p009_rolling_max_return_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  EX (output_l: (@list Z)) ,
  “ (problem_9_pre ) ” 
  &&  “ (problem_9_spec lv output_l ) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.full out_pre out_size_pre output_l )
.

Definition p009_rolling_max_partial_solve_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_3 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
.

Definition p009_rolling_max_partial_solve_wit_4 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre < INT_MAX) ” 
  &&  “ (out_size_pre = numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ (problem_9_pre ) ” 
  &&  “ (list_int_range lv ) ” 
  &&  “ (problem_9_spec (sublist (0) (i) (lv)) out_prefix ) ” 
  &&  “ ((i = 0) -> (max = (INT_MIN))) ” 
  &&  “ ((0 < i) -> (max = (Znth (i - 1 ) out_prefix 0))) ” 
  &&  “ (INT_MIN <= max) ” 
  &&  “ (max <= INT_MAX) ”
  &&  (((out_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg out_pre 0 i out_prefix )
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
Axiom proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Axiom proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Axiom proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Axiom proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Axiom proof_of_p009_rolling_max_partial_solve_wit_1 : p009_rolling_max_partial_solve_wit_1.
Axiom proof_of_p009_rolling_max_partial_solve_wit_2 : p009_rolling_max_partial_solve_wit_2.
Axiom proof_of_p009_rolling_max_partial_solve_wit_3 : p009_rolling_max_partial_solve_wit_3.
Axiom proof_of_p009_rolling_max_partial_solve_wit_4 : p009_rolling_max_partial_solve_wit_4.

End VC_Correct.
