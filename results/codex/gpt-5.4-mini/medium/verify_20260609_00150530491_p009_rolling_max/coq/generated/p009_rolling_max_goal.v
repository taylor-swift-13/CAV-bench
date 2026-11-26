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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg_shape out_pre 0 i )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "max" ) )) # Int  |-> (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))))
  **  (((out_pre + (i * sizeof(INT) ) )) # Int  |-> (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))))
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p009_rolling_max_safety_wit_5 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg_shape out_pre 0 i )
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "max" ) )) # Int  |-> (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))))
  **  (((out_pre + (i * sizeof(INT) ) )) # Int  |-> (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))))
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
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
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.undef_full out_pre out_size_pre )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ ((INT_MIN) = (running_max_val ((INT_MIN)) ((sublist (0) (0) (lv))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 0 )
  **  (IntArray.undef_seg out_pre 0 out_size_pre )
.

Definition p009_rolling_max_entail_wit_2_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.seg_shape out_pre 0 i )
  **  (((out_pre + (i * sizeof(INT) ) )) # Int  |-> (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))))
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ”
  &&  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 (i + 1 ) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
.

Definition p009_rolling_max_entail_wit_2_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.seg_shape out_pre 0 i )
  **  (((out_pre + (i * sizeof(INT) ) )) # Int  |-> (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))))
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size_pre) ” 
  &&  “ ((running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ”
  &&  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 (i + 1 ) )
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
.

Definition p009_rolling_max_return_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (out_size0: Z) (out0: Z) (numbers_size0: Z) (numbers0: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ (i >= numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 i )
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
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_2 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (((numbers_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i numbers_pre i 0 numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_3_pure := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "max" ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ ((running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((Znth i lv 0) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((Znth i lv 0) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((Znth i lv 0) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ”
.

Definition p009_rolling_max_partial_solve_wit_3_aux := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "max" ) )) # Int  |-> (Znth i lv 0))
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ ((running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((Znth i lv 0) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((Znth i lv 0) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((Znth i lv 0) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((Znth i lv 0) > max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  ((( &( "max" ) )) # Int  |-> (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))))
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_3 := p009_rolling_max_partial_solve_wit_3_pure -> p009_rolling_max_partial_solve_wit_3_aux.

Definition p009_rolling_max_partial_solve_wit_4_pure := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ ((running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ”
.

Definition p009_rolling_max_partial_solve_wit_4_aux := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (max: Z) (i: Z) ,
  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  (IntArray.full numbers_pre numbers_size_pre lv )
  **  ((( &( "max" ) )) # Int  |-> max)
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ ((running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))) = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ” 
  &&  “ ((Znth i lv 0) <= max) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) (i) (lv))))) ”
  &&  ((( &( "max" ) )) # Int  |-> (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv)))))
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
.

Definition p009_rolling_max_partial_solve_wit_4 := p009_rolling_max_partial_solve_wit_4_pure -> p009_rolling_max_partial_solve_wit_4_aux.

Definition p009_rolling_max_which_implies_wit_1 := 
forall (out_size_pre: Z) (out_pre: Z) (numbers_size_pre: Z) (numbers_pre: Z) (lv: (@list Z)) (i: Z) (max: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < numbers_size_pre) ” 
  &&  “ (max = (running_max_val ((INT_MIN)) ((sublist (0) ((i + 1 )) (lv))))) ”
  &&  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "out_size" ) )) # Int  |-> out_size_pre)
  **  (IntArray.full numbers_pre numbers_size_pre lv )
  **  (IntArray.seg_shape out_pre 0 i )
  **  (IntArray.undef_seg out_pre i out_size_pre )
|--
  (IntArray.seg_shape out_pre 0 i )
  **  (((out_pre + (i * sizeof(INT) ) )) # Int  |-> max)
  **  (IntArray.undef_seg out_pre (i + 1 ) out_size_pre )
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
Axiom proof_of_p009_rolling_max_partial_solve_wit_3_pure : p009_rolling_max_partial_solve_wit_3_pure.
Axiom proof_of_p009_rolling_max_partial_solve_wit_3 : p009_rolling_max_partial_solve_wit_3.
Axiom proof_of_p009_rolling_max_partial_solve_wit_4_pure : p009_rolling_max_partial_solve_wit_4_pure.
Axiom proof_of_p009_rolling_max_partial_solve_wit_4 : p009_rolling_max_partial_solve_wit_4.
Axiom proof_of_p009_rolling_max_which_implies_wit_1 : p009_rolling_max_which_implies_wit_1.

End VC_Correct.
