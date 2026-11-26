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
Require Import p133_sum_squares.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function sum_squares -----*)

Definition sum_squares_safety_wit_1 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) ,
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sum_squares_safety_wit_2 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sum_squares_safety_wit_3 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (((Znth i nums 0) <> (INT_MIN)) \/ ((Znth i dens 0) <> (-1))) ” 
  &&  “ ((Znth i dens 0) <> 0) ”
) \/
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (((Znth i nums 0) <> (INT_MIN)) \/ ((Znth i dens 0) <> (-1))) ” 
  &&  “ ((Znth i dens 0) <> 0) ”
).

Definition sum_squares_safety_wit_3_split_goal_1 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (((Znth i nums 0) <> (INT_MIN)) \/ ((Znth i dens 0) <> (-1))) ”
.

Definition sum_squares_safety_wit_3_split_goal_2 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
  **  ((( &( "q" ) )) # Int  |->_)
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((Znth i dens 0) <> 0) ”
.

Definition sum_squares_safety_wit_4 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |-> ((Znth i nums 0) ÷ (Znth i dens 0) ))
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (((Znth i nums 0) <> (INT_MIN)) \/ ((Znth i dens 0) <> (-1))) ” 
  &&  “ ((Znth i dens 0) <> 0) ”
) \/
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |-> ((Znth i nums 0) ÷ (Znth i dens 0) ))
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (((Znth i nums 0) <> (INT_MIN)) \/ ((Znth i dens 0) <> (-1))) ” 
  &&  “ ((Znth i dens 0) <> 0) ”
).

Definition sum_squares_safety_wit_4_split_goal_1 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |-> ((Znth i nums 0) ÷ (Znth i dens 0) ))
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ (((Znth i nums 0) <> (INT_MIN)) \/ ((Znth i dens 0) <> (-1))) ”
.

Definition sum_squares_safety_wit_4_split_goal_2 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
  **  ((( &( "r" ) )) # Int  |->_)
  **  ((( &( "q" ) )) # Int  |-> ((Znth i nums 0) ÷ (Znth i dens 0) ))
  **  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
|--
  “ ((Znth i dens 0) <> 0) ”
.

Definition sum_squares_safety_wit_5 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = q)) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sum_squares_safety_wit_6 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r > 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((q + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (q + 1 )) ”
) \/
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r > 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((q + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (q + 1 )) ”
).

Definition sum_squares_safety_wit_6_split_goal_1 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r > 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((q + 1 ) <= INT_MAX) ”
.

Definition sum_squares_safety_wit_6_split_goal_2 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r > 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((INT_MIN) <= (q + 1 )) ”
.

Definition sum_squares_safety_wit_7 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r > 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sum_squares_safety_wit_8 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((sum + (z * z ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (z * z ) )) ”
) \/
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((sum + (z * z ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + (z * z ) )) ”
).

Definition sum_squares_safety_wit_8_split_goal_1 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((sum + (z * z ) ) <= INT_MAX) ”
.

Definition sum_squares_safety_wit_8_split_goal_2 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((INT_MIN) <= (sum + (z * z ) )) ”
.

Definition sum_squares_safety_wit_9 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((z * z ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (z * z )) ”
) \/
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((z * z ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (z * z )) ”
).

Definition sum_squares_safety_wit_9_split_goal_1 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((z * z ) <= INT_MAX) ”
.

Definition sum_squares_safety_wit_9_split_goal_2 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "q" ) )) # Int  |-> q)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((INT_MIN) <= (z * z )) ”
.

Definition sum_squares_safety_wit_10 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  ((( &( "size" ) )) # Int  |-> size_pre)
  **  ((( &( "numerators" ) )) # Ptr  |-> numerators_pre)
  **  ((( &( "denominators" ) )) # Ptr  |-> denominators_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> (sum + (z * z ) ))
  **  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sum_squares_entail_wit_1 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) ,
  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= size_pre) ” 
  &&  “ (problem_133_prefix_z nums dens 0 0 ) ”
  &&  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
) \/
(
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) ,
  TT && emp 
|--
  “ (problem_133_prefix_z nums dens 0 0 ) ”
  &&  emp
).

Definition sum_squares_entail_wit_1_split_goal_1 := 
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) ,
  (problem_133_prefix_z nums dens 0 0 )
.

Definition sum_squares_entail_wit_2 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
|--
  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < size_pre) ” 
  &&  “ (((Znth i nums 0) ÷ (Znth i dens 0) ) = ((Znth i nums 0) ÷ (Znth i dens 0) )) ” 
  &&  “ (((Znth i nums 0) % ( (Znth i dens 0) ) ) = ((Znth i nums 0) % ( (Znth i dens 0) ) )) ” 
  &&  “ (((Znth i nums 0) ÷ (Znth i dens 0) ) = ((Znth i nums 0) ÷ (Znth i dens 0) )) ” 
  &&  “ (problem_133_prefix_z nums dens i sum ) ”
  &&  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
.

Definition sum_squares_entail_wit_3_1 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r <= 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < size_pre) ” 
  &&  “ (q = ((Znth i nums 0) ÷ (Znth i dens 0) )) ” 
  &&  “ (r = ((Znth i nums 0) % ( (Znth i dens 0) ) )) ” 
  &&  “ (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0)))) ” 
  &&  “ (problem_133_prefix_z nums dens i sum ) ”
  &&  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
) \/
(
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r <= 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  TT && emp 
|--
  “ (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0)))) ”
  &&  emp
).

Definition sum_squares_entail_wit_3_1_split_goal_1 := 
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r <= 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))
.

Definition sum_squares_entail_wit_3_2 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r > 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < size_pre) ” 
  &&  “ (q = ((Znth i nums 0) ÷ (Znth i dens 0) )) ” 
  &&  “ (r = ((Znth i nums 0) % ( (Znth i dens 0) ) )) ” 
  &&  “ ((q + 1 ) = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0)))) ” 
  &&  “ (problem_133_prefix_z nums dens i sum ) ”
  &&  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
) \/
(
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r > 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  TT && emp 
|--
  “ ((q + 1 ) = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0)))) ”
  &&  emp
).

Definition sum_squares_entail_wit_3_2_split_goal_1 := 
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (r > 0)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i < size_pre)) (PreH9 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH10 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH11 : (z = q)) (PreH12 : (problem_133_prefix_z nums dens i sum )) ,
  ((q + 1 ) = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))
.

Definition sum_squares_entail_wit_4 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= size_pre) ” 
  &&  “ (problem_133_prefix_z nums dens (i + 1 ) (sum + (z * z ) ) ) ”
  &&  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
) \/
(
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  TT && emp 
|--
  “ (problem_133_prefix_z nums dens (i + 1 ) (sum + (z * z ) ) ) ”
  &&  emp
).

Definition sum_squares_entail_wit_4_split_goal_1 := 
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (i: Z) (q: Z) (r: Z) (z: Z) (sum: Z) (PreH1 : (0 <= size_pre)) (PreH2 : (size_pre < INT_MAX)) (PreH3 : ((Zlength (nums)) = size_pre)) (PreH4 : ((Zlength (dens)) = size_pre)) (PreH5 : (problem_133_pre_z nums dens )) (PreH6 : (0 <= i)) (PreH7 : (i < size_pre)) (PreH8 : (q = ((Znth i nums 0) ÷ (Znth i dens 0) ))) (PreH9 : (r = ((Znth i nums 0) % ( (Znth i dens 0) ) ))) (PreH10 : (z = (ceil_ratio_133 ((Znth i nums 0)) ((Znth i dens 0))))) (PreH11 : (problem_133_prefix_z nums dens i sum )) ,
  (problem_133_prefix_z nums dens (i + 1 ) (sum + (z * z ) ) )
.

Definition sum_squares_return_wit_1 := 
(
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i >= size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (problem_133_spec_z nums dens sum ) ”
  &&  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
) \/
(
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i >= size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  TT && emp 
|--
  “ (problem_133_spec_z nums dens sum ) ”
  &&  emp
).

Definition sum_squares_return_wit_1_split_goal_1 := 
forall (size_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i >= size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (problem_133_spec_z nums dens sum )
.

Definition sum_squares_partial_solve_wit_1 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (i < size_pre) ” 
  &&  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size_pre) ” 
  &&  “ (problem_133_prefix_z nums dens i sum ) ”
  &&  (((numerators_pre + (i * sizeof(INT)))) # Int  |-> (Znth i nums 0))
  **  (IntArray.missing_i numerators_pre i 0 size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
.

Definition sum_squares_partial_solve_wit_2 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (i < size_pre) ” 
  &&  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size_pre) ” 
  &&  “ (problem_133_prefix_z nums dens i sum ) ”
  &&  (((denominators_pre + (i * sizeof(INT)))) # Int  |-> (Znth i dens 0))
  **  (IntArray.missing_i denominators_pre i 0 size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
.

Definition sum_squares_partial_solve_wit_3 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full denominators_pre size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
|--
  “ (i < size_pre) ” 
  &&  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size_pre) ” 
  &&  “ (problem_133_prefix_z nums dens i sum ) ”
  &&  (((numerators_pre + (i * sizeof(INT)))) # Int  |-> (Znth i nums 0))
  **  (IntArray.missing_i numerators_pre i 0 size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
.

Definition sum_squares_partial_solve_wit_4 := 
forall (size_pre: Z) (denominators_pre: Z) (numerators_pre: Z) (dens: (@list Z)) (nums: (@list Z)) (sum: Z) (i: Z) (PreH1 : (i < size_pre)) (PreH2 : (0 <= size_pre)) (PreH3 : (size_pre < INT_MAX)) (PreH4 : ((Zlength (nums)) = size_pre)) (PreH5 : ((Zlength (dens)) = size_pre)) (PreH6 : (problem_133_pre_z nums dens )) (PreH7 : (0 <= i)) (PreH8 : (i <= size_pre)) (PreH9 : (problem_133_prefix_z nums dens i sum )) ,
  (IntArray.full numerators_pre size_pre nums )
  **  (IntArray.full denominators_pre size_pre dens )
|--
  “ (i < size_pre) ” 
  &&  “ (0 <= size_pre) ” 
  &&  “ (size_pre < INT_MAX) ” 
  &&  “ ((Zlength (nums)) = size_pre) ” 
  &&  “ ((Zlength (dens)) = size_pre) ” 
  &&  “ (problem_133_pre_z nums dens ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= size_pre) ” 
  &&  “ (problem_133_prefix_z nums dens i sum ) ”
  &&  (((denominators_pre + (i * sizeof(INT)))) # Int  |-> (Znth i dens 0))
  **  (IntArray.missing_i denominators_pre i 0 size_pre dens )
  **  (IntArray.full numerators_pre size_pre nums )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_sum_squares_safety_wit_1 : sum_squares_safety_wit_1.
Axiom proof_of_sum_squares_safety_wit_2 : sum_squares_safety_wit_2.
Axiom proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Axiom proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Axiom proof_of_sum_squares_safety_wit_5 : sum_squares_safety_wit_5.
Axiom proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Axiom proof_of_sum_squares_safety_wit_7 : sum_squares_safety_wit_7.
Axiom proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Axiom proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Axiom proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Axiom proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Axiom proof_of_sum_squares_entail_wit_2 : sum_squares_entail_wit_2.
Axiom proof_of_sum_squares_entail_wit_3_1 : sum_squares_entail_wit_3_1.
Axiom proof_of_sum_squares_entail_wit_3_2 : sum_squares_entail_wit_3_2.
Axiom proof_of_sum_squares_entail_wit_4 : sum_squares_entail_wit_4.
Axiom proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Axiom proof_of_sum_squares_partial_solve_wit_1 : sum_squares_partial_solve_wit_1.
Axiom proof_of_sum_squares_partial_solve_wit_2 : sum_squares_partial_solve_wit_2.
Axiom proof_of_sum_squares_partial_solve_wit_3 : sum_squares_partial_solve_wit_3.
Axiom proof_of_sum_squares_partial_solve_wit_4 : sum_squares_partial_solve_wit_4.

End VC_Correct.
