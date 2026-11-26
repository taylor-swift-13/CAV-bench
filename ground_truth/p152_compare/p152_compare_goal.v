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
forall (x_pre: Z) (PreH1 : (INT_MIN < x_pre)) (PreH2 : (x_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition abs_safety_wit_2 := 
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (x_pre <> (INT_MIN)) ”
.

Definition abs_return_wit_1 := 
(
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
) \/
(
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (x_pre = (Zabs (x_pre))) ”
  &&  emp
).

Definition abs_return_wit_1_split_goal_1 := 
forall (x_pre: Z) (PreH1 : (x_pre >= 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  (x_pre = (Zabs (x_pre)))
.

Definition abs_return_wit_2 := 
(
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
) \/
(
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ ((-x_pre) = (Zabs (x_pre))) ”
  &&  emp
).

Definition abs_return_wit_2_split_goal_1 := 
forall (x_pre: Z) (PreH1 : (x_pre < 0)) (PreH2 : (INT_MIN < x_pre)) (PreH3 : (x_pre <= INT_MAX)) ,
  ((-x_pre) = (Zabs (x_pre)))
.

(*----- Function p152_compare -----*)

Definition p152_compare_safety_wit_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (PreH1 : (game_size_pre < guess_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= game_size_pre)) (PreH4 : (game_size_pre < INT_MAX)) (PreH5 : (0 <= guess_size_pre)) (PreH6 : (guess_size_pre < INT_MAX)) (PreH7 : (game_size_pre = (Zlength (game_l)))) (PreH8 : (guess_size_pre = (Zlength (guess_l)))) (PreH9 : (game_size_pre = guess_size_pre)) (PreH10 : (problem_152_pre game_l guess_l )) (PreH11 : (compare_int_range game_l guess_l )) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ False ”
.

Definition p152_compare_safety_wit_2 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (game_size_pre >= guess_size_pre)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= game_size_pre)) (PreH5 : (game_size_pre < INT_MAX)) (PreH6 : (0 <= guess_size_pre)) (PreH7 : (guess_size_pre < INT_MAX)) (PreH8 : (game_size_pre = (Zlength (game_l)))) (PreH9 : (guess_size_pre = (Zlength (guess_l)))) (PreH10 : (game_size_pre = guess_size_pre)) (PreH11 : (problem_152_pre game_l guess_l )) (PreH12 : (compare_int_range game_l guess_l )) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 guess_size_pre )
  **  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p152_compare_safety_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (game_size_pre >= guess_size_pre)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= game_size_pre)) (PreH6 : (game_size_pre < INT_MAX)) (PreH7 : (0 <= guess_size_pre)) (PreH8 : (guess_size_pre < INT_MAX)) (PreH9 : (game_size_pre = (Zlength (game_l)))) (PreH10 : (guess_size_pre = (Zlength (guess_l)))) (PreH11 : (game_size_pre = guess_size_pre)) (PreH12 : (problem_152_pre game_l guess_l )) (PreH13 : (compare_int_range game_l guess_l )) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 guess_size_pre )
  **  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ False ”
.

Definition p152_compare_safety_wit_4 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (game_size_pre >= guess_size_pre)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= game_size_pre)) (PreH6 : (game_size_pre < INT_MAX)) (PreH7 : (0 <= guess_size_pre)) (PreH8 : (guess_size_pre < INT_MAX)) (PreH9 : (game_size_pre = (Zlength (game_l)))) (PreH10 : (guess_size_pre = (Zlength (guess_l)))) (PreH11 : (game_size_pre = guess_size_pre)) (PreH12 : (problem_152_pre game_l guess_l )) (PreH13 : (compare_int_range game_l guess_l )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 guess_size_pre )
  **  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p152_compare_safety_wit_5 := 
(
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "diff" ) )) # Int  |->_)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
) \/
(
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "diff" ) )) # Int  |->_)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
).

Definition p152_compare_safety_wit_5_split_goal_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "diff" ) )) # Int  |->_)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ”
.

Definition p152_compare_safety_wit_5_split_goal_2 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "diff" ) )) # Int  |->_)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ ((INT_MIN) <= ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
.

Definition p152_compare_safety_wit_6 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (out: Z) (data: Z) (n: Z) (i: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (n = game_size_pre)) (PreH4 : (n = guess_size_pre)) (PreH5 : (0 <= game_size_pre)) (PreH6 : (game_size_pre < INT_MAX)) (PreH7 : (0 <= guess_size_pre)) (PreH8 : (guess_size_pre < INT_MAX)) (PreH9 : (game_size_pre = (Zlength (game_l)))) (PreH10 : (guess_size_pre = (Zlength (guess_l)))) (PreH11 : (game_size_pre = guess_size_pre)) (PreH12 : (problem_152_pre game_l guess_l )) (PreH13 : (compare_int_range game_l guess_l )) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) = (Zlength (output_l)))) (PreH17 : (compare_prefix (i + 1 ) game_l guess_l output_l )) ,
  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l )
  **  (IntArray.undef_seg data (i + 1 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p152_compare_entail_wit_1 := 
(
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (game_size_pre >= guess_size_pre)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= game_size_pre)) (PreH6 : (game_size_pre < INT_MAX)) (PreH7 : (0 <= guess_size_pre)) (PreH8 : (guess_size_pre < INT_MAX)) (PreH9 : (game_size_pre = (Zlength (game_l)))) (PreH10 : (guess_size_pre = (Zlength (guess_l)))) (PreH11 : (game_size_pre = guess_size_pre)) (PreH12 : (problem_152_pre game_l guess_l )) (PreH13 : (compare_int_range game_l guess_l )) ,
  (IntArray.undef_full retval_2 guess_size_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  EX (output_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (guess_size_pre = game_size_pre) ” 
  &&  “ (guess_size_pre = guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (compare_prefix 0 game_l guess_l output_l ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 guess_size_pre )
) \/
(
forall (guess_size_pre: Z) (game_size_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (game_size_pre >= guess_size_pre)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= game_size_pre)) (PreH6 : (game_size_pre < INT_MAX)) (PreH7 : (0 <= guess_size_pre)) (PreH8 : (guess_size_pre < INT_MAX)) (PreH9 : (game_size_pre = (Zlength (game_l)))) (PreH10 : (guess_size_pre = (Zlength (guess_l)))) (PreH11 : (game_size_pre = guess_size_pre)) (PreH12 : (problem_152_pre game_l guess_l )) (PreH13 : (compare_int_range game_l guess_l )) ,
  TT && emp 
|--
  “ (compare_prefix 0 game_l guess_l (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition p152_compare_entail_wit_1_split_goal_1 := 
forall (guess_size_pre: Z) (game_size_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (game_size_pre >= guess_size_pre)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= game_size_pre)) (PreH6 : (game_size_pre < INT_MAX)) (PreH7 : (0 <= guess_size_pre)) (PreH8 : (guess_size_pre < INT_MAX)) (PreH9 : (game_size_pre = (Zlength (game_l)))) (PreH10 : (guess_size_pre = (Zlength (guess_l)))) (PreH11 : (game_size_pre = guess_size_pre)) (PreH12 : (problem_152_pre game_l guess_l )) (PreH13 : (compare_int_range game_l guess_l )) ,
  (compare_prefix 0 game_l guess_l (@nil Z) )
.

Definition p152_compare_entail_wit_1_split_goal_2 := 
forall (guess_size_pre: Z) (game_size_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (game_size_pre >= guess_size_pre)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= game_size_pre)) (PreH6 : (game_size_pre < INT_MAX)) (PreH7 : (0 <= guess_size_pre)) (PreH8 : (guess_size_pre < INT_MAX)) (PreH9 : (game_size_pre = (Zlength (game_l)))) (PreH10 : (guess_size_pre = (Zlength (guess_l)))) (PreH11 : (game_size_pre = guess_size_pre)) (PreH12 : (problem_152_pre game_l guess_l )) (PreH13 : (compare_int_range game_l guess_l )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition p152_compare_entail_wit_2 := 
(
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) ))))) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = game_size_pre)) (PreH6 : (n = guess_size_pre)) (PreH7 : (0 <= game_size_pre)) (PreH8 : (game_size_pre < INT_MAX)) (PreH9 : (0 <= guess_size_pre)) (PreH10 : (guess_size_pre < INT_MAX)) (PreH11 : (game_size_pre = (Zlength (game_l)))) (PreH12 : (guess_size_pre = (Zlength (guess_l)))) (PreH13 : (game_size_pre = guess_size_pre)) (PreH14 : (problem_152_pre game_l guess_l )) (PreH15 : (compare_int_range game_l guess_l )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (i = (Zlength (output_l_2)))) (PreH19 : (compare_prefix i game_l guess_l output_l_2 )) ,
  (IntArray.seg data 0 (i + 1 ) (app (output_l_2) ((cons (retval) ((@nil Z))))) )
  **  (IntArray.undef_seg data (i + 1 ) n )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ ((i + 1 ) = (Zlength (output_l))) ” 
  &&  “ (compare_prefix (i + 1 ) game_l guess_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l )
  **  (IntArray.undef_seg data (i + 1 ) n )
) \/
(
forall (guess_size_pre: Z) (game_size_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) ))))) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = game_size_pre)) (PreH6 : (n = guess_size_pre)) (PreH7 : (0 <= game_size_pre)) (PreH8 : (game_size_pre < INT_MAX)) (PreH9 : (0 <= guess_size_pre)) (PreH10 : (guess_size_pre < INT_MAX)) (PreH11 : (game_size_pre = (Zlength (game_l)))) (PreH12 : (guess_size_pre = (Zlength (guess_l)))) (PreH13 : (game_size_pre = guess_size_pre)) (PreH14 : (problem_152_pre game_l guess_l )) (PreH15 : (compare_int_range game_l guess_l )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (i = (Zlength (output_l_2)))) (PreH19 : (compare_prefix i game_l guess_l output_l_2 )) ,
  TT && emp 
|--
  “ (compare_prefix (i + 1 ) game_l guess_l (app (output_l_2) ((cons (retval) ((@nil Z))))) ) ” 
  &&  “ ((i + 1 ) = (Zlength ((app (output_l_2) ((cons (retval) ((@nil Z)))))))) ”
  &&  emp
).

Definition p152_compare_entail_wit_2_split_goal_1 := 
forall (guess_size_pre: Z) (game_size_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) ))))) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = game_size_pre)) (PreH6 : (n = guess_size_pre)) (PreH7 : (0 <= game_size_pre)) (PreH8 : (game_size_pre < INT_MAX)) (PreH9 : (0 <= guess_size_pre)) (PreH10 : (guess_size_pre < INT_MAX)) (PreH11 : (game_size_pre = (Zlength (game_l)))) (PreH12 : (guess_size_pre = (Zlength (guess_l)))) (PreH13 : (game_size_pre = guess_size_pre)) (PreH14 : (problem_152_pre game_l guess_l )) (PreH15 : (compare_int_range game_l guess_l )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (i = (Zlength (output_l_2)))) (PreH19 : (compare_prefix i game_l guess_l output_l_2 )) ,
  (compare_prefix (i + 1 ) game_l guess_l (app (output_l_2) ((cons (retval) ((@nil Z))))) )
.

Definition p152_compare_entail_wit_2_split_goal_2 := 
forall (guess_size_pre: Z) (game_size_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) ))))) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = game_size_pre)) (PreH6 : (n = guess_size_pre)) (PreH7 : (0 <= game_size_pre)) (PreH8 : (game_size_pre < INT_MAX)) (PreH9 : (0 <= guess_size_pre)) (PreH10 : (guess_size_pre < INT_MAX)) (PreH11 : (game_size_pre = (Zlength (game_l)))) (PreH12 : (guess_size_pre = (Zlength (guess_l)))) (PreH13 : (game_size_pre = guess_size_pre)) (PreH14 : (problem_152_pre game_l guess_l )) (PreH15 : (compare_int_range game_l guess_l )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (i = (Zlength (output_l_2)))) (PreH19 : (compare_prefix i game_l guess_l output_l_2 )) ,
  ((i + 1 ) = (Zlength ((app (output_l_2) ((cons (retval) ((@nil Z))))))))
.

Definition p152_compare_entail_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (out: Z) (data: Z) (n: Z) (i: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (n = game_size_pre)) (PreH4 : (n = guess_size_pre)) (PreH5 : (0 <= game_size_pre)) (PreH6 : (game_size_pre < INT_MAX)) (PreH7 : (0 <= guess_size_pre)) (PreH8 : (guess_size_pre < INT_MAX)) (PreH9 : (game_size_pre = (Zlength (game_l)))) (PreH10 : (guess_size_pre = (Zlength (guess_l)))) (PreH11 : (game_size_pre = guess_size_pre)) (PreH12 : (problem_152_pre game_l guess_l )) (PreH13 : (compare_int_range game_l guess_l )) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) = (Zlength (output_l_2)))) (PreH17 : (compare_prefix (i + 1 ) game_l guess_l output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l_2 )
  **  (IntArray.undef_seg data (i + 1 ) n )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((i + 1 ) = (Zlength (output_l))) ” 
  &&  “ (compare_prefix (i + 1 ) game_l guess_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 (i + 1 ) output_l )
  **  (IntArray.undef_seg data (i + 1 ) n )
.

Definition p152_compare_return_wit_1 := 
(
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (compare_prefix i game_l guess_l output_l_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data_2 0 i output_l_2 )
  **  (IntArray.undef_seg data_2 i n )
|--
  EX (output_l: (@list Z))  (output_size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (output_size = game_size_pre) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (problem_152_spec game_l guess_l output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full data output_size output_l )
) \/
(
forall (guess_size_pre: Z) (game_size_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (compare_prefix i game_l guess_l output_l_2 )) ,
  TT && emp 
|--
  “ (problem_152_spec game_l guess_l output_l_2 ) ”
  &&  emp
).

Definition p152_compare_return_wit_1_split_goal_1 := 
forall (guess_size_pre: Z) (game_size_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l_2: (@list Z)) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l_2)))) (PreH18 : (compare_prefix i game_l guess_l output_l_2 )) ,
  (problem_152_spec game_l guess_l output_l_2 )
.

Definition p152_compare_partial_solve_wit_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (PreH1 : (0 <= game_size_pre)) (PreH2 : (game_size_pre < INT_MAX)) (PreH3 : (0 <= guess_size_pre)) (PreH4 : (guess_size_pre < INT_MAX)) (PreH5 : (game_size_pre = (Zlength (game_l)))) (PreH6 : (guess_size_pre = (Zlength (guess_l)))) (PreH7 : (game_size_pre = guess_size_pre)) (PreH8 : (problem_152_pre game_l guess_l )) (PreH9 : (compare_int_range game_l guess_l )) ,
  (IntArray.full game_pre game_size_pre game_l )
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
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (PreH1 : (game_size_pre >= guess_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= game_size_pre)) (PreH4 : (game_size_pre < INT_MAX)) (PreH5 : (0 <= guess_size_pre)) (PreH6 : (guess_size_pre < INT_MAX)) (PreH7 : (game_size_pre = (Zlength (game_l)))) (PreH8 : (guess_size_pre = (Zlength (guess_l)))) (PreH9 : (game_size_pre = guess_size_pre)) (PreH10 : (problem_152_pre game_l guess_l )) (PreH11 : (compare_int_range game_l guess_l )) ,
  ((( &( "n" ) )) # Int  |-> guess_size_pre)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
|--
  “ (guess_size_pre >= 0) ” 
  &&  “ (guess_size_pre < INT_MAX) ”
.

Definition p152_compare_partial_solve_wit_2_aux := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (retval: Z) (PreH1 : (game_size_pre >= guess_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= game_size_pre)) (PreH4 : (game_size_pre < INT_MAX)) (PreH5 : (0 <= guess_size_pre)) (PreH6 : (guess_size_pre < INT_MAX)) (PreH7 : (game_size_pre = (Zlength (game_l)))) (PreH8 : (guess_size_pre = (Zlength (guess_l)))) (PreH9 : (game_size_pre = guess_size_pre)) (PreH10 : (problem_152_pre game_l guess_l )) (PreH11 : (compare_int_range game_l guess_l )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> guess_size_pre)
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
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> guess_size_pre)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
.

Definition p152_compare_partial_solve_wit_2 := p152_compare_partial_solve_wit_2_pure -> p152_compare_partial_solve_wit_2_aux.

Definition p152_compare_partial_solve_wit_3 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (compare_prefix i game_l guess_l output_l )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full game_pre game_size_pre game_l )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (compare_prefix i game_l guess_l output_l ) ”
  &&  (((game_pre + (i * sizeof(INT)))) # Int  |-> (Znth i game_l 0))
  **  (IntArray.missing_i game_pre i 0 game_size_pre game_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_4 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (compare_prefix i game_l guess_l output_l ) ”
  &&  (((guess_pre + (i * sizeof(INT)))) # Int  |-> (Znth i guess_l 0))
  **  (IntArray.missing_i guess_pre i 0 guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_5_pure := 
(
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "diff" ) )) # Int  |-> ((Znth i game_l 0) - (Znth i guess_l 0) ))
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ (INT_MIN < ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
) \/
(
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (guess_size_pre <= INT_MAX)) (PreH4 : (game_size_pre <= INT_MAX)) (PreH5 : (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (guess_size_pre >= INT_MIN)) (PreH9 : (game_size_pre >= INT_MIN)) (PreH10 : (((Znth i game_l 0) - (Znth i guess_l 0) ) >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (n = game_size_pre)) (PreH15 : (n = guess_size_pre)) (PreH16 : (0 <= game_size_pre)) (PreH17 : (game_size_pre < INT_MAX)) (PreH18 : (0 <= guess_size_pre)) (PreH19 : (guess_size_pre < INT_MAX)) (PreH20 : (game_size_pre = (Zlength (game_l)))) (PreH21 : (guess_size_pre = (Zlength (guess_l)))) (PreH22 : (game_size_pre = guess_size_pre)) (PreH23 : (problem_152_pre game_l guess_l )) (PreH24 : (compare_int_range game_l guess_l )) (PreH25 : (0 <= i)) (PreH26 : (i <= n)) (PreH27 : (i = (Zlength (output_l)))) (PreH28 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "diff" ) )) # Int  |-> ((Znth i game_l 0) - (Znth i guess_l 0) ))
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (INT_MIN < ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
).

Definition p152_compare_partial_solve_wit_5_pure_split_goal_1 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (guess_size_pre <= INT_MAX)) (PreH4 : (game_size_pre <= INT_MAX)) (PreH5 : (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (n >= INT_MIN)) (PreH8 : (guess_size_pre >= INT_MIN)) (PreH9 : (game_size_pre >= INT_MIN)) (PreH10 : (((Znth i game_l 0) - (Znth i guess_l 0) ) >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (out <> 0)) (PreH13 : (data <> 0)) (PreH14 : (n = game_size_pre)) (PreH15 : (n = guess_size_pre)) (PreH16 : (0 <= game_size_pre)) (PreH17 : (game_size_pre < INT_MAX)) (PreH18 : (0 <= guess_size_pre)) (PreH19 : (guess_size_pre < INT_MAX)) (PreH20 : (game_size_pre = (Zlength (game_l)))) (PreH21 : (guess_size_pre = (Zlength (guess_l)))) (PreH22 : (game_size_pre = guess_size_pre)) (PreH23 : (problem_152_pre game_l guess_l )) (PreH24 : (compare_int_range game_l guess_l )) (PreH25 : (0 <= i)) (PreH26 : (i <= n)) (PreH27 : (i = (Zlength (output_l)))) (PreH28 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "diff" ) )) # Int  |-> ((Znth i game_l 0) - (Znth i guess_l 0) ))
  **  ((( &( "game" ) )) # Ptr  |-> game_pre)
  **  ((( &( "guess" ) )) # Ptr  |-> guess_pre)
  **  ((( &( "game_size" ) )) # Int  |-> game_size_pre)
  **  ((( &( "guess_size" ) )) # Int  |-> guess_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (INT_MIN < ((Znth i game_l 0) - (Znth i guess_l 0) )) ”
.

Definition p152_compare_partial_solve_wit_5_aux := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n = game_size_pre)) (PreH5 : (n = guess_size_pre)) (PreH6 : (0 <= game_size_pre)) (PreH7 : (game_size_pre < INT_MAX)) (PreH8 : (0 <= guess_size_pre)) (PreH9 : (guess_size_pre < INT_MAX)) (PreH10 : (game_size_pre = (Zlength (game_l)))) (PreH11 : (guess_size_pre = (Zlength (guess_l)))) (PreH12 : (game_size_pre = guess_size_pre)) (PreH13 : (problem_152_pre game_l guess_l )) (PreH14 : (compare_int_range game_l guess_l )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (i = (Zlength (output_l)))) (PreH18 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (((Znth i game_l 0) - (Znth i guess_l 0) ) <= INT_MAX) ” 
  &&  “ (INT_MIN < ((Znth i game_l 0) - (Znth i guess_l 0) )) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (compare_prefix i game_l guess_l output_l ) ”
  &&  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
.

Definition p152_compare_partial_solve_wit_5 := p152_compare_partial_solve_wit_5_pure -> p152_compare_partial_solve_wit_5_aux.

Definition p152_compare_partial_solve_wit_6 := 
forall (guess_size_pre: Z) (guess_pre: Z) (game_size_pre: Z) (game_pre: Z) (guess_l: (@list Z)) (game_l: (@list Z)) (output_l: (@list Z)) (i: Z) (n: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) ))))) (PreH2 : (i < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n = game_size_pre)) (PreH6 : (n = guess_size_pre)) (PreH7 : (0 <= game_size_pre)) (PreH8 : (game_size_pre < INT_MAX)) (PreH9 : (0 <= guess_size_pre)) (PreH10 : (guess_size_pre < INT_MAX)) (PreH11 : (game_size_pre = (Zlength (game_l)))) (PreH12 : (guess_size_pre = (Zlength (guess_l)))) (PreH13 : (game_size_pre = guess_size_pre)) (PreH14 : (problem_152_pre game_l guess_l )) (PreH15 : (compare_int_range game_l guess_l )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (i = (Zlength (output_l)))) (PreH19 : (compare_prefix i game_l guess_l output_l )) ,
  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
  **  (IntArray.undef_seg data i n )
|--
  “ (retval = (Zabs (((Znth i game_l 0) - (Znth i guess_l 0) )))) ” 
  &&  “ (i < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n = game_size_pre) ” 
  &&  “ (n = guess_size_pre) ” 
  &&  “ (0 <= game_size_pre) ” 
  &&  “ (game_size_pre < INT_MAX) ” 
  &&  “ (0 <= guess_size_pre) ” 
  &&  “ (guess_size_pre < INT_MAX) ” 
  &&  “ (game_size_pre = (Zlength (game_l))) ” 
  &&  “ (guess_size_pre = (Zlength (guess_l))) ” 
  &&  “ (game_size_pre = guess_size_pre) ” 
  &&  “ (problem_152_pre game_l guess_l ) ” 
  &&  “ (compare_int_range game_l guess_l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i = (Zlength (output_l))) ” 
  &&  “ (compare_prefix i game_l guess_l output_l ) ”
  &&  (((data + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (i + 1 ) n )
  **  (IntArray.full guess_pre guess_size_pre guess_l )
  **  (IntArray.full game_pre game_size_pre game_l )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> n)
  **  (IntArray.seg data 0 i output_l )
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
