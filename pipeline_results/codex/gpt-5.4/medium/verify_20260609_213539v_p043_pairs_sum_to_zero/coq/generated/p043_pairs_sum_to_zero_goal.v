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
Require Import p043_pairs_sum_to_zero.
From SimpleC.EE.CAV.verify_20260609_213539v_p043_pairs_sum_to_zero
               Require Import p043_pairs_sum_to_zero_lib.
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

(*----- Function p043_pairs_sum_to_zero -----*)

Definition p043_pairs_sum_to_zero_safety_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p043_pairs_sum_to_zero_safety_wit_2 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l: Z) (l_size: Z) (i: Z) ,
  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l_size" ) )) # Int  |-> l_size)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  (IntArray.full l l_size input_l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p043_pairs_sum_to_zero_safety_wit_3 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l: Z) (l_size: Z) (i: Z) ,
  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l_size" ) )) # Int  |-> l_size)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  (IntArray.full l l_size input_l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p043_pairs_sum_to_zero_safety_wit_4 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size: Z) (i_2: Z) (l: Z) (j: Z) (l_size_2: Z) (i: Z) ,
  “ (j < l_size_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_2) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i j l_size_2 ) ” 
  &&  “ (i_2 < l_size) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i_2 l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l)
|--
  “ (((Znth i input_l 0) + (Znth j input_l 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i input_l 0) + (Znth j input_l 0) )) ”
.

Definition p043_pairs_sum_to_zero_safety_wit_5 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size: Z) (i: Z) (l: Z) (j: Z) (l_size_2: Z) (i_2: Z) ,
  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p043_pairs_sum_to_zero_safety_wit_6 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size: Z) (i: Z) (l: Z) (j: Z) (l_size_2: Z) (i_2: Z) ,
  “ (((Znth i_2 input_l 0) + (Znth j input_l 0) ) = 0) ” 
  &&  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p043_pairs_sum_to_zero_safety_wit_7 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size: Z) (i: Z) (l: Z) (j: Z) (l_size_2: Z) (i_2: Z) ,
  “ (((Znth i_2 input_l 0) + (Znth j input_l 0) ) <> 0) ” 
  &&  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p043_pairs_sum_to_zero_safety_wit_8 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size: Z) (i_2: Z) (l: Z) (j: Z) (l_size_2: Z) (i: Z) ,
  “ (j >= l_size_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size_2) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i j l_size_2 ) ” 
  &&  “ (i_2 < l_size) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i_2 l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_2)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  (IntArray.full l l_size_2 input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p043_pairs_sum_to_zero_safety_wit_9 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l: Z) (l_size: Z) (i: Z) ,
  “ (i >= l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "l_size" ) )) # Int  |-> l_size)
  **  ((( &( "l" ) )) # Ptr  |-> l)
  **  (IntArray.full l l_size input_l )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p043_pairs_sum_to_zero_entail_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ” 
  &&  “ (no_zero_sum_outer input_l 0 l_size_pre ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l_pre l_size_pre input_l )
.

Definition p043_pairs_sum_to_zero_entail_wit_2 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l: Z) (l_size: Z) (i: Z) ,
  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size input_l )
|--
  “ (0 <= i) ” 
  &&  “ (i < l_size) ” 
  &&  “ ((i + 1 ) <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_inner input_l i (i + 1 ) l_size ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size input_l )
.

Definition p043_pairs_sum_to_zero_entail_wit_3 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size: Z) (i: Z) (l: Z) (j: Z) (l_size_2: Z) (i_2: Z) ,
  “ (((Znth i_2 input_l 0) + (Znth j input_l 0) ) <> 0) ” 
  &&  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
|--
  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 (j + 1 ) l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
.

Definition p043_pairs_sum_to_zero_entail_wit_4 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size_2: Z) (i_2: Z) (l: Z) (j: Z) (l_size: Z) (i: Z) ,
  “ (j >= l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < l_size) ” 
  &&  “ ((i + 1 ) <= j) ” 
  &&  “ (j <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_inner input_l i j l_size ) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_outer input_l i_2 l_size_2 ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full l l_size input_l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l (i + 1 ) l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size input_l )
  **  ((( &( "j" ) )) # Int  |->_)
.

Definition p043_pairs_sum_to_zero_return_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (l: Z) (l_size: Z) (i: Z) ,
  “ (i >= l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size input_l )
|--
  (“ (0 = 0) ” 
  &&  “ (problem_43_spec input_l false ) ”
  &&  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (“ (0 <> 0) ” 
  &&  “ (problem_43_spec input_l true ) ”
  &&  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p043_pairs_sum_to_zero_return_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (input_l: (@list Z)) (l_size: Z) (i: Z) (l: Z) (j: Z) (l_size_2: Z) (i_2: Z) ,
  “ (((Znth i_2 input_l 0) + (Znth j input_l 0) ) = 0) ” 
  &&  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
|--
  (“ (1 = 0) ” 
  &&  “ (problem_43_spec input_l false ) ”
  &&  (IntArray.full l_pre l_size_pre input_l ))
  ||
  (“ (1 <> 0) ” 
  &&  “ (problem_43_spec input_l true ) ”
  &&  (IntArray.full l_pre l_size_pre input_l ))
.

Definition p043_pairs_sum_to_zero_partial_solve_wit_1 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size: Z) (i: Z) (l: Z) (j: Z) (l_size_2: Z) (i_2: Z) ,
  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
|--
  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (((l + (i_2 * sizeof(INT) ) )) # Int  |-> (Znth i_2 input_l 0))
  **  (IntArray.missing_i l i_2 0 l_size_2 input_l )
.

Definition p043_pairs_sum_to_zero_partial_solve_wit_2 := 
forall (l_size_pre: Z) (input_l: (@list Z)) (l_size: Z) (i: Z) (l: Z) (j: Z) (l_size_2: Z) (i_2: Z) ,
  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (IntArray.full l l_size_2 input_l )
|--
  “ (j < l_size_2) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 < l_size_2) ” 
  &&  “ ((i_2 + 1 ) <= j) ” 
  &&  “ (j <= l_size_2) ” 
  &&  “ (pair_sum_int_range input_l l_size_2 ) ” 
  &&  “ (no_zero_sum_inner input_l i_2 j l_size_2 ) ” 
  &&  “ (i < l_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= l_size) ” 
  &&  “ (pair_sum_int_range input_l l_size ) ” 
  &&  “ (no_zero_sum_outer input_l i l_size ) ” 
  &&  “ (0 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (problem_43_pre input_l ) ” 
  &&  “ (pair_sum_int_range input_l l_size_pre ) ”
  &&  (((l + (j * sizeof(INT) ) )) # Int  |-> (Znth j input_l 0))
  **  (IntArray.missing_i l j 0 l_size_2 input_l )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_1 : p043_pairs_sum_to_zero_safety_wit_1.
Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_2 : p043_pairs_sum_to_zero_safety_wit_2.
Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_3 : p043_pairs_sum_to_zero_safety_wit_3.
Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_4 : p043_pairs_sum_to_zero_safety_wit_4.
Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_5 : p043_pairs_sum_to_zero_safety_wit_5.
Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_6 : p043_pairs_sum_to_zero_safety_wit_6.
Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_7 : p043_pairs_sum_to_zero_safety_wit_7.
Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_8 : p043_pairs_sum_to_zero_safety_wit_8.
Axiom proof_of_p043_pairs_sum_to_zero_safety_wit_9 : p043_pairs_sum_to_zero_safety_wit_9.
Axiom proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Axiom proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Axiom proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Axiom proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Axiom proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Axiom proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Axiom proof_of_p043_pairs_sum_to_zero_partial_solve_wit_1 : p043_pairs_sum_to_zero_partial_solve_wit_1.
Axiom proof_of_p043_pairs_sum_to_zero_partial_solve_wit_2 : p043_pairs_sum_to_zero_partial_solve_wit_2.

End VC_Correct.
