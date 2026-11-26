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
Require Import p152_compare.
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

(*----- Function p152_compare -----*)

Definition p152_compare_safety_wit_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) ,
  “ (game_size_pre < guess_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ False ”
.

Definition p152_compare_safety_wit_2 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ”
  &&  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full data guess_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p152_compare_safety_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) ,
  “ (data = 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ”
  &&  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full data guess_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
|--
  “ False ”
.

Definition p152_compare_safety_wit_4 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) ,
  “ (data <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full data guess_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p152_compare_safety_wit_5 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l: (@list Z)) (n: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (IntArray.full guess_pre n guess_l )
  **  (IntArray.full game_pre n game_l )
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
  **  ((( &( "diff" ) )) # Int  |->_)
  **  ((( &( "value" ) )) # Int  |->_)
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
.

Definition p152_compare_safety_wit_6 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l: (@list Z)) (out: Z) (data: Z) (out_data: Z) (i: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (compare_prefix (i + 1 ) game_l guess_l (app (prefix_l) ((cons ((Zabs (((Znth (i) (game_l) (0)) - (Znth (i) (guess_l) (0)) )))) (nil)))) ) ”
  &&  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (prefix_l) ((cons ((Zabs (((Znth (i) (game_l) (0)) - (Znth (i) (guess_l) (0)) )))) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) guess_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p152_compare_entail_wit_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (game_size_pre >= guess_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  (IntArray.undef_full retval_2 guess_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  EX (out_data: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 = out_data) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full retval_2 guess_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
.

Definition p152_compare_entail_wit_2 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) ,
  “ (data <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data_2) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full data guess_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
|--
  EX (prefix_l: (@list Z))  (out_data: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (compare_prefix 0 game_l guess_l prefix_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 0 prefix_l )
  **  (IntArray.undef_seg data 0 guess_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
.

Definition p152_compare_entail_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l_2: (@list Z)) (i: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (i < guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= guess_size_pre) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i prefix_l_2 )
  **  (IntArray.undef_seg data i guess_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
|--
  EX (prefix_l: (@list Z))  (out_data: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i guess_size_pre )
.

Definition p152_compare_entail_wit_4 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l_2: (@list Z)) (n: Z) (out: Z) (data: Z) (out_data_2: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l_2 ) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (prefix_l_2) ((cons (retval) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) n )
  **  (IntArray.full guess_pre n guess_l )
  **  (IntArray.full game_pre n game_l )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((( &( "diff" ) )) # Int  |-> ((Znth i game_l 0) - (Znth i guess_l 0) ))
  **  ((( &( "value" ) )) # Int  |-> retval)
|--
  EX (prefix_l: (@list Z))  (out_data: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (compare_prefix (i + 1 ) game_l guess_l (app (prefix_l) ((cons ((Zabs (((Znth (i) (game_l) (0)) - (Znth (i) (guess_l) (0)) )))) (nil)))) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (prefix_l) ((cons ((Zabs (((Znth (i) (game_l) (0)) - (Znth (i) (guess_l) (0)) )))) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) guess_size_pre )
  **  ((( &( "diff" ) )) # Int  |-> ((Znth (i) (game_l) (0)) - (Znth (i) (guess_l) (0)) ))
  **  ((( &( "value" ) )) # Int  |-> (Zabs (((Znth (i) (game_l) (0)) - (Znth (i) (guess_l) (0)) ))))
.

Definition p152_compare_entail_wit_5 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l_2: (@list Z)) (out: Z) (data: Z) (out_data_2: Z) (i: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (compare_prefix (i + 1 ) game_l guess_l (app (prefix_l_2) ((cons ((Zabs (((Znth (i) (game_l) (0)) - (Znth (i) (guess_l) (0)) )))) (nil)))) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) (app (prefix_l_2) ((cons ((Zabs (((Znth (i) (game_l) (0)) - (Znth (i) (guess_l) (0)) )))) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) guess_size_pre )
|--
  EX (prefix_l: (@list Z))  (out_data: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= guess_size_pre) ” 
  &&  “ (compare_prefix (i + 1 ) game_l guess_l prefix_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) prefix_l )
  **  (IntArray.undef_seg data (i + 1 ) guess_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
.

Definition p152_compare_entail_wit_6 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l: (@list Z)) (i: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (i >= guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= guess_size_pre) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i guess_size_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (i = guess_size_pre) ” 
  &&  “ (compare_prefix guess_size_pre game_l guess_l output_l ) ” 
  &&  “ (problem_152_spec game_l guess_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full data guess_size_pre output_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
.

Definition p152_compare_return_wit_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (out: Z) (data_2: Z) (out_data: Z) (i: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (data_2 = out_data) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (i = guess_size_pre) ” 
  &&  “ (compare_prefix guess_size_pre game_l guess_l output_l_2 ) ” 
  &&  “ (problem_152_spec game_l guess_l output_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre guess_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full data_2 guess_size_pre output_l_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = game_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_152_spec game_l guess_l output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full data output_size output_l )
.

Definition p152_compare_partial_solve_wit_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
.

Definition p152_compare_partial_solve_wit_2_pure := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) ,
  “ (game_size_pre >= guess_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (guess_size_pre >= 0) ” 
  &&  “ (guess_size_pre < INT_MAX) ”
.

Definition p152_compare_partial_solve_wit_2_aux := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) ,
  “ (game_size_pre >= guess_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (guess_size_pre >= 0) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre >= guess_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
.

Definition p152_compare_partial_solve_wit_2 := p152_compare_partial_solve_wit_2_pure -> p152_compare_partial_solve_wit_2_aux.

Definition p152_compare_partial_solve_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l: (@list Z)) (n: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full game_pre n game_l )
  **  (IntArray.full guess_pre n guess_l )
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (((game_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i game_l 0))
  **  (IntArray.missing_i game_pre i 0 n game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full guess_pre n guess_l )
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_4 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l: (@list Z)) (n: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (IntArray.full game_pre n game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.full guess_pre n guess_l )
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (((guess_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i guess_l 0))
  **  (IntArray.missing_i guess_pre i 0 n guess_l )
  **  (IntArray.full game_pre n game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_5_pure := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l: (@list Z)) (n: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (IntArray.full guess_pre n guess_l )
  **  (IntArray.full game_pre n game_l )
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
  **  ((( &( "diff" ) )) # Int  |-> ((Znth i game_l 0) - (Znth i guess_l 0) ))
  **  ((( &( "value" ) )) # Int  |->_)
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ (INT_MIN < ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
.

Definition p152_compare_partial_solve_wit_5_aux := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l: (@list Z)) (n: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) ,
  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (IntArray.full guess_pre n guess_l )
  **  (IntArray.full game_pre n game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ (INT_MIN < ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (IntArray.full guess_pre n guess_l )
  **  (IntArray.full game_pre n game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_5 := p152_compare_partial_solve_wit_5_pure -> p152_compare_partial_solve_wit_5_aux.

Definition p152_compare_partial_solve_wit_6 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (prefix_l: (@list Z)) (n: Z) (out: Z) (data: Z) (out_data: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (IntArray.full guess_pre n guess_l )
  **  (IntArray.full game_pre n game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.seg data 0 i prefix_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < game_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < guess_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (game_l))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (Zlength (guess_l))) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l prefix_l ) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n )
  **  (IntArray.full guess_pre n guess_l )
  **  (IntArray.full game_pre n game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  (IntArray.seg data 0 i prefix_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_p152_compare_safety_wit_1 : p152_compare_safety_wit_1.
Axiom proof_of_p152_compare_safety_wit_2 : p152_compare_safety_wit_2.
Axiom proof_of_p152_compare_safety_wit_3 : p152_compare_safety_wit_3.
Axiom proof_of_p152_compare_safety_wit_4 : p152_compare_safety_wit_4.
Axiom proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Axiom proof_of_p152_compare_safety_wit_6 : p152_compare_safety_wit_6.
Axiom proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Axiom proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Axiom proof_of_p152_compare_entail_wit_3 : p152_compare_entail_wit_3.
Axiom proof_of_p152_compare_entail_wit_4 : p152_compare_entail_wit_4.
Axiom proof_of_p152_compare_entail_wit_5 : p152_compare_entail_wit_5.
Axiom proof_of_p152_compare_entail_wit_6 : p152_compare_entail_wit_6.
Axiom proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Axiom proof_of_p152_compare_partial_solve_wit_1 : p152_compare_partial_solve_wit_1.
Axiom proof_of_p152_compare_partial_solve_wit_2_pure : p152_compare_partial_solve_wit_2_pure.
Axiom proof_of_p152_compare_partial_solve_wit_2 : p152_compare_partial_solve_wit_2.
Axiom proof_of_p152_compare_partial_solve_wit_3 : p152_compare_partial_solve_wit_3.
Axiom proof_of_p152_compare_partial_solve_wit_4 : p152_compare_partial_solve_wit_4.
Axiom proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Axiom proof_of_p152_compare_partial_solve_wit_5 : p152_compare_partial_solve_wit_5.
Axiom proof_of_p152_compare_partial_solve_wit_6 : p152_compare_partial_solve_wit_6.

End VC_Correct.
