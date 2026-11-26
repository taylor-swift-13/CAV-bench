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
Require Import p030_get_positive.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function get_positive -----*)

Definition get_positive_safety_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : ((Zlength (input)) = l_size_pre)) (PreH5 : (problem_30_pre_z input )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_positive_safety_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : ((Zlength (input)) = l_size_pre)) (PreH6 : (problem_30_pre_z input )) ,
  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_positive_safety_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : ((Zlength (input)) = l_size_pre)) (PreH7 : (problem_30_pre_z input )) ,
  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input )
|--
  “ False ”
.

Definition get_positive_safety_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : ((Zlength (input)) = l_size_pre)) (PreH7 : (problem_30_pre_z input )) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_positive_safety_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : ((Zlength (input)) = l_size_pre)) (PreH7 : (problem_30_pre_z input )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_positive_safety_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= l_size_pre)) (PreH4 : (output_size = (Zlength (output_list)))) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= i)) (PreH7 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.full l_pre l_size_pre input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_positive_safety_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_list) ((cons ((Znth i input 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition get_positive_safety_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_list) ((cons ((Znth i input 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_positive_safety_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_list) ((cons ((Znth i input 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_positive_safety_wit_10 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) <= 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.full l_pre l_size_pre input )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_positive_entail_wit_1 := 
(
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : ((Zlength (input)) = l_size_pre)) (PreH7 : (problem_30_pre_z input )) ,
  (IntArray.undef_full retval_2 l_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input )
|--
  EX (output_list: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (0 = (Zlength (output_list))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (problem_30_prefix_z input 0 output_list ) ”
  &&  (IntArray.full l_pre l_size_pre input )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg retval_2 0 0 output_list )
  **  (IntArray.undef_seg retval_2 0 l_size_pre )
) \/
(
forall (l_size_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : ((Zlength (input)) = l_size_pre)) (PreH7 : (problem_30_pre_z input )) ,
  TT && emp 
|--
  “ (problem_30_prefix_z input 0 (@nil Z) ) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ”
  &&  emp
).

Definition get_positive_entail_wit_1_split_goal_1 := 
forall (l_size_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : ((Zlength (input)) = l_size_pre)) (PreH7 : (problem_30_pre_z input )) ,
  (problem_30_prefix_z input 0 (@nil Z) )
.

Definition get_positive_entail_wit_1_split_goal_2 := 
forall (l_size_pre: Z) (input: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : ((Zlength (input)) = l_size_pre)) (PreH7 : (problem_30_pre_z input )) ,
  (0 = (Zlength ((@nil Z))))
.

Definition get_positive_entail_wit_2_1 := 
(
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list_2: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list_2)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list_2 )) ,
  (IntArray.seg data 0 (output_size + 1 ) (app (output_list_2) ((cons ((Znth i input 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (output_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_list))) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= (i + 1 )) ” 
  &&  “ (problem_30_prefix_z input (i + 1 ) output_list ) ”
  &&  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size + 1 ) output_list )
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
) \/
(
forall (l_size_pre: Z) (input: (@list Z)) (output_list_2: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list_2)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list_2 )) ,
  TT && emp 
|--
  “ (problem_30_prefix_z input (i + 1 ) (app (output_list_2) ((cons ((Znth i input 0)) ((@nil Z))))) ) ” 
  &&  “ ((output_size + 1 ) = (Zlength ((app (output_list_2) ((cons ((Znth i input 0)) ((@nil Z)))))))) ”
  &&  emp
).

Definition get_positive_entail_wit_2_1_split_goal_1 := 
forall (l_size_pre: Z) (input: (@list Z)) (output_list_2: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list_2)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list_2 )) ,
  (problem_30_prefix_z input (i + 1 ) (app (output_list_2) ((cons ((Znth i input 0)) ((@nil Z))))) )
.

Definition get_positive_entail_wit_2_1_split_goal_2 := 
forall (l_size_pre: Z) (input: (@list Z)) (output_list_2: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list_2)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list_2 )) ,
  ((output_size + 1 ) = (Zlength ((app (output_list_2) ((cons ((Znth i input 0)) ((@nil Z))))))))
.

Definition get_positive_entail_wit_2_2 := 
(
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list_2: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) <= 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list_2)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list_2 )) ,
  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list_2 )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  EX (output_list: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (output_list))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (i + 1 )) ” 
  &&  “ (problem_30_prefix_z input (i + 1 ) output_list ) ”
  &&  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
  **  (IntArray.undef_seg data output_size l_size_pre )
) \/
(
forall (l_size_pre: Z) (input: (@list Z)) (output_list_2: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) <= 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list_2)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list_2 )) ,
  TT && emp 
|--
  “ (problem_30_prefix_z input (i + 1 ) output_list_2 ) ”
  &&  emp
).

Definition get_positive_entail_wit_2_2_split_goal_1 := 
forall (l_size_pre: Z) (input: (@list Z)) (output_list_2: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) <= 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list_2)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list_2 )) ,
  (problem_30_prefix_z input (i + 1 ) output_list_2 )
.

Definition get_positive_return_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data_2: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : (i >= l_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= l_size_pre)) (PreH4 : (output_size = (Zlength (output_list)))) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= i)) (PreH7 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data_2 0 output_size output_list )
  **  (IntArray.undef_seg data_2 output_size l_size_pre )
|--
  (EX (size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data = 0) ” 
  &&  “ (size = 0) ”
  &&  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size))
  ||
  (EX (output: (@list Z))  (size: Z)  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size <= l_size_pre) ” 
  &&  “ ((Zlength (output)) = size) ” 
  &&  “ (problem_30_spec_z input output ) ”
  &&  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size output )
  **  (IntArray.undef_seg data size l_size_pre ))
.

Definition get_positive_partial_solve_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (PreH1 : (0 <= l_size_pre)) (PreH2 : (l_size_pre < INT_MAX)) (PreH3 : ((Zlength (input)) = l_size_pre)) (PreH4 : (problem_30_pre_z input )) ,
  (IntArray.full l_pre l_size_pre input )
|--
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (input)) = l_size_pre) ” 
  &&  “ (problem_30_pre_z input ) ”
  &&  (IntArray.full l_pre l_size_pre input )
.

Definition get_positive_partial_solve_wit_2_pure := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : ((Zlength (input)) = l_size_pre)) (PreH5 : (problem_30_pre_z input )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input )
|--
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ”
.

Definition get_positive_partial_solve_wit_2_aux := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : ((Zlength (input)) = l_size_pre)) (PreH5 : (problem_30_pre_z input )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input )
|--
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (input)) = l_size_pre) ” 
  &&  “ (problem_30_pre_z input ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full l_pre l_size_pre input )
.

Definition get_positive_partial_solve_wit_2 := get_positive_partial_solve_wit_2_pure -> get_positive_partial_solve_wit_2_aux.

Definition get_positive_partial_solve_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= l_size_pre)) (PreH4 : (output_size = (Zlength (output_list)))) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= i)) (PreH7 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ (i < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (output_list))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (problem_30_prefix_z input i output_list ) ”
  &&  (((l_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
  **  (IntArray.undef_seg data output_size l_size_pre )
.

Definition get_positive_partial_solve_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ ((Znth i input 0) > 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (output_list))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (problem_30_prefix_z input i output_list ) ”
  &&  (((l_pre + (i * sizeof(INT)))) # Int  |-> (Znth i input 0))
  **  (IntArray.missing_i l_pre i 0 l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
  **  (IntArray.undef_seg data output_size l_size_pre )
.

Definition get_positive_partial_solve_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (input: (@list Z)) (data: Z) (out: Z) (output_list: (@list Z)) (output_size: Z) (i: Z) (PreH1 : ((Znth i input 0) > 0)) (PreH2 : (i < l_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= l_size_pre)) (PreH5 : (output_size = (Zlength (output_list)))) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= i)) (PreH8 : (problem_30_prefix_z input i output_list )) ,
  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
  **  (IntArray.undef_seg data output_size l_size_pre )
|--
  “ ((Znth i input 0) > 0) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (output_size = (Zlength (output_list))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= i) ” 
  &&  “ (problem_30_prefix_z input i output_list ) ”
  &&  (((data + (output_size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) l_size_pre )
  **  (IntArray.full l_pre l_size_pre input )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 output_size output_list )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_get_positive_safety_wit_1 : get_positive_safety_wit_1.
Axiom proof_of_get_positive_safety_wit_2 : get_positive_safety_wit_2.
Axiom proof_of_get_positive_safety_wit_3 : get_positive_safety_wit_3.
Axiom proof_of_get_positive_safety_wit_4 : get_positive_safety_wit_4.
Axiom proof_of_get_positive_safety_wit_5 : get_positive_safety_wit_5.
Axiom proof_of_get_positive_safety_wit_6 : get_positive_safety_wit_6.
Axiom proof_of_get_positive_safety_wit_7 : get_positive_safety_wit_7.
Axiom proof_of_get_positive_safety_wit_8 : get_positive_safety_wit_8.
Axiom proof_of_get_positive_safety_wit_9 : get_positive_safety_wit_9.
Axiom proof_of_get_positive_safety_wit_10 : get_positive_safety_wit_10.
Axiom proof_of_get_positive_entail_wit_1 : get_positive_entail_wit_1.
Axiom proof_of_get_positive_entail_wit_2_1 : get_positive_entail_wit_2_1.
Axiom proof_of_get_positive_entail_wit_2_2 : get_positive_entail_wit_2_2.
Axiom proof_of_get_positive_return_wit_1 : get_positive_return_wit_1.
Axiom proof_of_get_positive_partial_solve_wit_1 : get_positive_partial_solve_wit_1.
Axiom proof_of_get_positive_partial_solve_wit_2_pure : get_positive_partial_solve_wit_2_pure.
Axiom proof_of_get_positive_partial_solve_wit_2 : get_positive_partial_solve_wit_2.
Axiom proof_of_get_positive_partial_solve_wit_3 : get_positive_partial_solve_wit_3.
Axiom proof_of_get_positive_partial_solve_wit_4 : get_positive_partial_solve_wit_4.
Axiom proof_of_get_positive_partial_solve_wit_5 : get_positive_partial_solve_wit_5.

End VC_Correct.
