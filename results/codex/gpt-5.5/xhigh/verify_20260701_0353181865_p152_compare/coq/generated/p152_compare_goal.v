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
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (data: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full data n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p152_compare_safety_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (data: Z) (n: Z) ,
  “ (data = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full data n )
|--
  “ False ”
.

Definition p152_compare_safety_wit_4 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (data: Z) (n: Z) ,
  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full data n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p152_compare_safety_wit_5 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) ,
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "diff" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
.

Definition p152_compare_safety_wit_6 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix: (@list Z)) (out: Z) (data: Z) (n: Z) (i: Z) (diff: Z) (value: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (value = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (output_prefix) ((cons (value) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) n )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p152_compare_entail_wit_1 := 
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
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (retval <> 0) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = guess_size_pre) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (guess_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
.

Definition p152_compare_entail_wit_2 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (n: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  (IntArray.undef_full retval n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (out <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full retval n )
.

Definition p152_compare_entail_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (data: Z) (n: Z) ,
  “ (data <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.undef_full data n )
|--
  EX (output_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = 0) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix 0 game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 0 output_prefix )
  **  (IntArray.undef_seg data 0 n )
.

Definition p152_compare_entail_wit_4 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix_2: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) ,
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix_2)) = i) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix_2 ) ”
  &&  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_prefix_2 )
  **  (IntArray.undef_seg data i n )
|--
  EX (output_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (INT_MIN < ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_entail_wit_5 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix_2: (@list Z)) (out: Z) (data: Z) (n: Z) (i: Z) (diff: Z) (retval: Z) ,
  “ (retval = (Zabs (diff))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix_2)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (INT_MIN < diff) ” 
  &&  “ (diff <= INT_MAX) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix_2 )
  **  (IntArray.undef_seg data i n )
|--
  EX (output_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_entail_wit_6 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix_2: (@list Z)) (out: Z) (data: Z) (n: Z) (i: Z) (diff: Z) (value: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix_2)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (value = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix_2 ) ”
  &&  (IntArray.seg data 0 (i + 1 ) (app (output_prefix_2) ((cons (value) (nil)))) )
  **  (IntArray.undef_seg data (i + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  EX (output_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = (i + 1 )) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix (i + 1 ) game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) output_prefix )
  **  (IntArray.undef_seg data (i + 1 ) n )
.

Definition p152_compare_return_wit_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix: (@list Z)) (i: Z) (n: Z) (data_2: Z) (out: Z) ,
  “ (i >= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data_2 0 i output_prefix )
  **  (IntArray.undef_seg data_2 i n )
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
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (n >= 0) ” 
  &&  “ (n < INT_MAX) ”
.

Definition p152_compare_partial_solve_wit_2_aux := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (out: Z) (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (n >= 0) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
.

Definition p152_compare_partial_solve_wit_2 := p152_compare_partial_solve_wit_2_pure -> p152_compare_partial_solve_wit_2_aux.

Definition p152_compare_partial_solve_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) ,
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
|--
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  (((game_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i game_l 0))
  **  (IntArray.missing_i game_pre i 0 game_size_pre game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_4 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) ,
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
|--
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  (((guess_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i guess_l 0))
  **  (IntArray.missing_i guess_pre i 0 guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_5_pure := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix: (@list Z)) (out: Z) (data: Z) (n: Z) (i: Z) (diff: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (INT_MIN < diff) ” 
  &&  “ (diff <= INT_MAX) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "diff" ) )) # Int  |-> diff)
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
|--
  “ (INT_MIN < diff) ” 
  &&  “ (diff <= INT_MAX) ”
.

Definition p152_compare_partial_solve_wit_5_aux := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix: (@list Z)) (out: Z) (data: Z) (n: Z) (i: Z) (diff: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (INT_MIN < diff) ” 
  &&  “ (diff <= INT_MAX) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
|--
  “ (INT_MIN < diff) ” 
  &&  “ (diff <= INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (INT_MIN < diff) ” 
  &&  “ (diff <= INT_MAX) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_5 := p152_compare_partial_solve_wit_5_pure -> p152_compare_partial_solve_wit_5_aux.

Definition p152_compare_partial_solve_wit_6 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_prefix: (@list Z)) (out: Z) (data: Z) (n: Z) (i: Z) (diff: Z) (value: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (value = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
  **  (IntArray.undef_seg data i n )
|--
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (game_l))) ” 
  &&  “ (n = (Zlength (guess_l))) ” 
  &&  “ ((Zlength (output_prefix)) = i) ” 
  &&  “ (diff = ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (value = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (compare_prefix i game_l guess_l output_prefix ) ”
  &&  (((data + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_prefix )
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
