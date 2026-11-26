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
Require Import p127_intersection.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p127_intersection -----*)

Definition p127_intersection_safety_wit_1 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "s1" ) )) # Int  |->_)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "e1" ) )) # Int  |->_)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p127_intersection_safety_wit_3 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "s2" ) )) # Int  |->_)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_4 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "e2" ) )) # Int  |->_)
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p127_intersection_safety_wit_5 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 1 i2 0) - (Znth 0 i2 0) )) ”
.

Definition p127_intersection_safety_wit_6 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 1 i2 0) - (Znth 0 i1 0) )) ”
.

Definition p127_intersection_safety_wit_7 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 1 i1 0) - (Znth 0 i2 0) )) ”
.

Definition p127_intersection_safety_wit_8 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 1 i1 0) - (Znth 0 i1 0) )) ”
.

Definition p127_intersection_safety_wit_9 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |-> ((Znth 1 i1 0) - (Znth 0 i1 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_10 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |-> ((Znth 1 i1 0) - (Znth 0 i2 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_11 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |-> ((Znth 1 i2 0) - (Znth 0 i1 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_12 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |-> ((Znth 1 i2 0) - (Znth 0 i2 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_13 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) < 2) ” 
  &&  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |-> ((Znth 1 i2 0) - (Znth 0 i2 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_14 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) < 2) ” 
  &&  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |-> ((Znth 1 i2 0) - (Znth 0 i1 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_15 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) < 2) ” 
  &&  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |-> ((Znth 1 i1 0) - (Znth 0 i2 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_16 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) < 2) ” 
  &&  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "l" ) )) # Int  |-> ((Znth 1 i1 0) - (Znth 0 i1 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_17 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) >= 2) ” 
  &&  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |-> ((Znth 1 i2 0) - (Znth 0 i2 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_18 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) >= 2) ” 
  &&  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |-> ((Znth 1 i2 0) - (Znth 0 i1 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_19 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) >= 2) ” 
  &&  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |-> ((Znth 1 i1 0) - (Znth 0 i2 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_20 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) >= 2) ” 
  &&  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "l" ) )) # Int  |-> ((Znth 1 i1 0) - (Znth 0 i1 0) ))
  **  ((( &( "inter2" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "inter1" ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "e2" ) )) # Int  |-> (Znth 1 i2 0))
  **  ((( &( "s2" ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "e1" ) )) # Int  |-> (Znth 1 i1 0))
  **  ((( &( "s1" ) )) # Int  |-> (Znth 0 i1 0))
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_21 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p127_intersection_safety_wit_22 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((l <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p127_intersection_safety_wit_23 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_24 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_25 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p127_intersection_safety_wit_26 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ ((i * i ) > l) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p127_intersection_entail_wit_1_1 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) >= 2) ” 
  &&  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (inter_start (i1) (i2))) ” 
  &&  “ ((Znth 1 i1 0) = (inter_end (i1) (i2))) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) = ((Znth 1 i1 0) - (Znth 0 i1 0) )) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= ((Znth 1 i1 0) - (Znth 0 i1 0) )) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) <= 2000000000) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= 44722) ” 
  &&  “ (prime_prefix 2 ((Znth 1 i1 0) - (Znth 0 i1 0) ) ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_entail_wit_1_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) >= 2) ” 
  &&  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (inter_start (i1) (i2))) ” 
  &&  “ ((Znth 1 i1 0) = (inter_end (i1) (i2))) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) = ((Znth 1 i1 0) - (Znth 0 i2 0) )) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= ((Znth 1 i1 0) - (Znth 0 i2 0) )) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) <= 2000000000) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= 44722) ” 
  &&  “ (prime_prefix 2 ((Znth 1 i1 0) - (Znth 0 i2 0) ) ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_entail_wit_1_3 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) >= 2) ” 
  &&  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (inter_start (i1) (i2))) ” 
  &&  “ ((Znth 1 i2 0) = (inter_end (i1) (i2))) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) = ((Znth 1 i2 0) - (Znth 0 i1 0) )) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= ((Znth 1 i2 0) - (Znth 0 i1 0) )) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) <= 2000000000) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= 44722) ” 
  &&  “ (prime_prefix 2 ((Znth 1 i2 0) - (Znth 0 i1 0) ) ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_entail_wit_1_4 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) >= 2) ” 
  &&  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (inter_start (i1) (i2))) ” 
  &&  “ ((Znth 1 i2 0) = (inter_end (i1) (i2))) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) = ((Znth 1 i2 0) - (Znth 0 i2 0) )) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= ((Znth 1 i2 0) - (Znth 0 i2 0) )) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) <= 2000000000) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= 44722) ” 
  &&  “ (prime_prefix 2 ((Znth 1 i2 0) - (Znth 0 i2 0) ) ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_entail_wit_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 44722) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_1 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ ((i * i ) > l) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (problem_127_spec i1 i2 1 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (inter2: Z) (inter1: Z) (e2: Z) (s2: Z) (e1: Z) (s1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (s1 = (Znth 0 i1 0)) ” 
  &&  “ (e1 = (Znth 1 i1 0)) ” 
  &&  “ (s2 = (Znth 0 i2 0)) ” 
  &&  “ (e2 = (Znth 1 i2 0)) ” 
  &&  “ (inter1 = (inter_start (i1) (i2))) ” 
  &&  “ (inter2 = (inter_end (i1) (i2))) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (l = (inter_len (i1) (i2))) ” 
  &&  “ (2 <= l) ” 
  &&  “ (l <= 2000000000) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= 44722) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_3 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) < 2) ” 
  &&  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_4 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) < 2) ” 
  &&  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_5 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) < 2) ” 
  &&  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_6 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) < 2) ” 
  &&  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_partial_solve_wit_1 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (((interval1_pre + (0 * sizeof(INT) ) )) # Int  |-> (Znth 0 i1 0))
  **  (IntArray.missing_i interval1_pre 0 0 interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_partial_solve_wit_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (((interval1_pre + (1 * sizeof(INT) ) )) # Int  |-> (Znth 1 i1 0))
  **  (IntArray.missing_i interval1_pre 1 0 interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_partial_solve_wit_3 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (((interval2_pre + (0 * sizeof(INT) ) )) # Int  |-> (Znth 0 i2 0))
  **  (IntArray.missing_i interval2_pre 0 0 interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
.

Definition p127_intersection_partial_solve_wit_4 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
|--
  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (((interval2_pre + (1 * sizeof(INT) ) )) # Int  |-> (Znth 1 i2 0))
  **  (IntArray.missing_i interval2_pre 1 0 interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p127_intersection_safety_wit_1 : p127_intersection_safety_wit_1.
Axiom proof_of_p127_intersection_safety_wit_2 : p127_intersection_safety_wit_2.
Axiom proof_of_p127_intersection_safety_wit_3 : p127_intersection_safety_wit_3.
Axiom proof_of_p127_intersection_safety_wit_4 : p127_intersection_safety_wit_4.
Axiom proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5.
Axiom proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6.
Axiom proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7.
Axiom proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8.
Axiom proof_of_p127_intersection_safety_wit_9 : p127_intersection_safety_wit_9.
Axiom proof_of_p127_intersection_safety_wit_10 : p127_intersection_safety_wit_10.
Axiom proof_of_p127_intersection_safety_wit_11 : p127_intersection_safety_wit_11.
Axiom proof_of_p127_intersection_safety_wit_12 : p127_intersection_safety_wit_12.
Axiom proof_of_p127_intersection_safety_wit_13 : p127_intersection_safety_wit_13.
Axiom proof_of_p127_intersection_safety_wit_14 : p127_intersection_safety_wit_14.
Axiom proof_of_p127_intersection_safety_wit_15 : p127_intersection_safety_wit_15.
Axiom proof_of_p127_intersection_safety_wit_16 : p127_intersection_safety_wit_16.
Axiom proof_of_p127_intersection_safety_wit_17 : p127_intersection_safety_wit_17.
Axiom proof_of_p127_intersection_safety_wit_18 : p127_intersection_safety_wit_18.
Axiom proof_of_p127_intersection_safety_wit_19 : p127_intersection_safety_wit_19.
Axiom proof_of_p127_intersection_safety_wit_20 : p127_intersection_safety_wit_20.
Axiom proof_of_p127_intersection_safety_wit_21 : p127_intersection_safety_wit_21.
Axiom proof_of_p127_intersection_safety_wit_22 : p127_intersection_safety_wit_22.
Axiom proof_of_p127_intersection_safety_wit_23 : p127_intersection_safety_wit_23.
Axiom proof_of_p127_intersection_safety_wit_24 : p127_intersection_safety_wit_24.
Axiom proof_of_p127_intersection_safety_wit_25 : p127_intersection_safety_wit_25.
Axiom proof_of_p127_intersection_safety_wit_26 : p127_intersection_safety_wit_26.
Axiom proof_of_p127_intersection_entail_wit_1_1 : p127_intersection_entail_wit_1_1.
Axiom proof_of_p127_intersection_entail_wit_1_2 : p127_intersection_entail_wit_1_2.
Axiom proof_of_p127_intersection_entail_wit_1_3 : p127_intersection_entail_wit_1_3.
Axiom proof_of_p127_intersection_entail_wit_1_4 : p127_intersection_entail_wit_1_4.
Axiom proof_of_p127_intersection_entail_wit_2 : p127_intersection_entail_wit_2.
Axiom proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Axiom proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Axiom proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Axiom proof_of_p127_intersection_return_wit_4 : p127_intersection_return_wit_4.
Axiom proof_of_p127_intersection_return_wit_5 : p127_intersection_return_wit_5.
Axiom proof_of_p127_intersection_return_wit_6 : p127_intersection_return_wit_6.
Axiom proof_of_p127_intersection_partial_solve_wit_1 : p127_intersection_partial_solve_wit_1.
Axiom proof_of_p127_intersection_partial_solve_wit_2 : p127_intersection_partial_solve_wit_2.
Axiom proof_of_p127_intersection_partial_solve_wit_3 : p127_intersection_partial_solve_wit_3.
Axiom proof_of_p127_intersection_partial_solve_wit_4 : p127_intersection_partial_solve_wit_4.

End VC_Correct.
