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
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_10 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_11 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_12 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_13 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l < 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_14 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l < 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_15 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l < 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_16 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l < 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_17 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l >= 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_18 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l >= 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_19 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l >= 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_20 := 
forall (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l >= 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p127_intersection_safety_wit_21 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p127_intersection_safety_wit_22 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p127_intersection_safety_wit_23 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p127_intersection_safety_wit_24 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p127_intersection_safety_wit_25 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) > l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ False ”
.

Definition p127_intersection_safety_wit_26 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) > l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ False ”
.

Definition p127_intersection_safety_wit_27 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) > l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ False ”
.

Definition p127_intersection_safety_wit_28 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) > l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ False ”
.

Definition p127_intersection_safety_wit_29 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((l <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p127_intersection_safety_wit_30 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((l <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p127_intersection_safety_wit_31 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((l <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p127_intersection_safety_wit_32 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((l <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p127_intersection_safety_wit_33 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_34 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_35 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_36 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_37 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_38 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_39 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_40 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p127_intersection_safety_wit_41 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p127_intersection_safety_wit_42 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p127_intersection_safety_wit_43 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p127_intersection_safety_wit_44 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "inter1" ) )) # Int  |-> inter1)
  **  ((( &( "s1" ) )) # Int  |-> s1)
  **  ((( &( "s2" ) )) # Int  |-> s2)
  **  ((( &( "inter2" ) )) # Int  |-> inter2)
  **  ((( &( "e1" ) )) # Int  |-> e1)
  **  ((( &( "e2" ) )) # Int  |-> e2)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p127_intersection_entail_wit_1_1 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  (“ ((Znth 0 i2 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i2 0)) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) = ((Znth 1 i2 0) - (Znth 0 i2 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i2 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i1 0)) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) = ((Znth 1 i2 0) - (Znth 0 i2 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i2 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i2 0)) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) = ((Znth 1 i2 0) - (Znth 0 i2 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i2 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i1 0)) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i2 0) ) = ((Znth 1 i2 0) - (Znth 0 i2 0) )) ”
  &&  emp)
.

Definition p127_intersection_entail_wit_1_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) >= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  (“ ((Znth 0 i1 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i1 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i2 0)) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) = ((Znth 1 i2 0) - (Znth 0 i1 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i1 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i1 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i1 0)) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) = ((Znth 1 i2 0) - (Znth 0 i1 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i1 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i1 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i2 0)) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) = ((Znth 1 i2 0) - (Znth 0 i1 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i1 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i1 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i2 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i2 0) = (Znth 1 i1 0)) ” 
  &&  “ (((Znth 1 i2 0) - (Znth 0 i1 0) ) = ((Znth 1 i2 0) - (Znth 0 i1 0) )) ”
  &&  emp)
.

Definition p127_intersection_entail_wit_1_3 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) <= (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  (“ ((Znth 0 i2 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i2 0)) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) = ((Znth 1 i1 0) - (Znth 0 i2 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i2 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i1 0)) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) = ((Znth 1 i1 0) - (Znth 0 i2 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i2 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i2 0)) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) = ((Znth 1 i1 0) - (Znth 0 i2 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i2 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i2 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i2 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i1 0)) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i2 0) ) = ((Znth 1 i1 0) - (Znth 0 i2 0) )) ”
  &&  emp)
.

Definition p127_intersection_entail_wit_1_4 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) ,
  “ ((Znth 1 i1 0) < (Znth 1 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) > (Znth 0 i2 0)) ” 
  &&  “ (interval1_size_pre = 2) ” 
  &&  “ (interval2_size_pre = 2) ” 
  &&  “ (problem_127_pre i1 i2 ) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ”
  &&  (IntArray.full interval2_pre interval2_size_pre i2 )
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
|--
  (“ ((Znth 0 i1 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i1 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i2 0)) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) = ((Znth 1 i1 0) - (Znth 0 i1 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i1 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i1 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i1 0)) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) = ((Znth 1 i1 0) - (Znth 0 i1 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i1 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i1 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i2 0)) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) = ((Znth 1 i1 0) - (Znth 0 i1 0) )) ”
  &&  emp)
  ||
  (“ ((Znth 0 i1 0) >= (Znth 0 i1 0)) ” 
  &&  “ ((Znth 0 i1 0) >= (Znth 0 i2 0)) ” 
  &&  “ ((Znth 0 i1 0) = (Znth 0 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i1 0)) ” 
  &&  “ ((Znth 1 i1 0) <= (Znth 1 i2 0)) ” 
  &&  “ ((Znth 1 i1 0) = (Znth 1 i1 0)) ” 
  &&  “ (((Znth 1 i1 0) - (Znth 0 i1 0) ) = ((Znth 1 i1 0) - (Znth 0 i1 0) )) ”
  &&  emp)
.

Definition p127_intersection_entail_wit_2_1 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l >= 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  emp
|--
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
.

Definition p127_intersection_entail_wit_2_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l >= 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  emp
|--
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
.

Definition p127_intersection_entail_wit_2_3 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l >= 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  emp
|--
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
.

Definition p127_intersection_entail_wit_2_4 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l >= 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  emp
|--
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= 2) ” 
  &&  “ ((2 * 2 ) <= l) ” 
  &&  “ (prime_prefix 2 l ) ”
  &&  ((( &( "interval1" ) )) # Ptr  |-> interval1_pre)
  **  ((( &( "interval1_size" ) )) # Int  |-> interval1_size_pre)
  **  ((( &( "interval2" ) )) # Ptr  |-> interval2_pre)
  **  ((( &( "interval2_size" ) )) # Int  |-> interval2_size_pre)
  **  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
.

Definition p127_intersection_entail_wit_3_1 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
.

Definition p127_intersection_entail_wit_3_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
.

Definition p127_intersection_entail_wit_3_3 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
.

Definition p127_intersection_entail_wit_3_4 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) <> 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
  ||
  (“ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ (((i + 1 ) * (i + 1 ) ) <= l) ” 
  &&  “ (prime_prefix (i + 1 ) l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 ))
.

Definition p127_intersection_return_wit_1 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_2 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_3 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_4 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (i: Z) (l: Z) (e2: Z) (e1: Z) (inter2: Z) (s2: Z) (s1: Z) (inter1: Z) ,
  “ ((l % ( i ) ) = 0) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (interval_int_range i1 ) ” 
  &&  “ (interval_int_range i2 ) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ” 
  &&  “ (2 <= l) ” 
  &&  “ (2 <= i) ” 
  &&  “ ((i * i ) <= l) ” 
  &&  “ (prime_prefix i l ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_5 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l < 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  emp
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_6 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l < 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s1) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  emp
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_7 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l < 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e2) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  emp
|--
  “ (problem_127_spec i1 i2 0 ) ”
  &&  (IntArray.full interval1_pre interval1_size_pre i1 )
  **  (IntArray.full interval2_pre interval2_size_pre i2 )
.

Definition p127_intersection_return_wit_8 := 
forall (interval2_size_pre: Z) (interval2_pre: Z) (interval1_size_pre: Z) (interval1_pre: Z) (i2: (@list Z)) (i1: (@list Z)) (inter1: Z) (s1: Z) (s2: Z) (inter2: Z) (e1: Z) (e2: Z) (l: Z) ,
  “ (l < 2) ” 
  &&  “ (inter1 >= s1) ” 
  &&  “ (inter1 >= s2) ” 
  &&  “ (inter1 = s2) ” 
  &&  “ (inter2 <= e1) ” 
  &&  “ (inter2 <= e2) ” 
  &&  “ (inter2 = e1) ” 
  &&  “ (l = (inter2 - inter1 )) ”
  &&  emp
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
Axiom proof_of_p127_intersection_safety_wit_27 : p127_intersection_safety_wit_27.
Axiom proof_of_p127_intersection_safety_wit_28 : p127_intersection_safety_wit_28.
Axiom proof_of_p127_intersection_safety_wit_29 : p127_intersection_safety_wit_29.
Axiom proof_of_p127_intersection_safety_wit_30 : p127_intersection_safety_wit_30.
Axiom proof_of_p127_intersection_safety_wit_31 : p127_intersection_safety_wit_31.
Axiom proof_of_p127_intersection_safety_wit_32 : p127_intersection_safety_wit_32.
Axiom proof_of_p127_intersection_safety_wit_33 : p127_intersection_safety_wit_33.
Axiom proof_of_p127_intersection_safety_wit_34 : p127_intersection_safety_wit_34.
Axiom proof_of_p127_intersection_safety_wit_35 : p127_intersection_safety_wit_35.
Axiom proof_of_p127_intersection_safety_wit_36 : p127_intersection_safety_wit_36.
Axiom proof_of_p127_intersection_safety_wit_37 : p127_intersection_safety_wit_37.
Axiom proof_of_p127_intersection_safety_wit_38 : p127_intersection_safety_wit_38.
Axiom proof_of_p127_intersection_safety_wit_39 : p127_intersection_safety_wit_39.
Axiom proof_of_p127_intersection_safety_wit_40 : p127_intersection_safety_wit_40.
Axiom proof_of_p127_intersection_safety_wit_41 : p127_intersection_safety_wit_41.
Axiom proof_of_p127_intersection_safety_wit_42 : p127_intersection_safety_wit_42.
Axiom proof_of_p127_intersection_safety_wit_43 : p127_intersection_safety_wit_43.
Axiom proof_of_p127_intersection_safety_wit_44 : p127_intersection_safety_wit_44.
Axiom proof_of_p127_intersection_entail_wit_1_1 : p127_intersection_entail_wit_1_1.
Axiom proof_of_p127_intersection_entail_wit_1_2 : p127_intersection_entail_wit_1_2.
Axiom proof_of_p127_intersection_entail_wit_1_3 : p127_intersection_entail_wit_1_3.
Axiom proof_of_p127_intersection_entail_wit_1_4 : p127_intersection_entail_wit_1_4.
Axiom proof_of_p127_intersection_entail_wit_2_1 : p127_intersection_entail_wit_2_1.
Axiom proof_of_p127_intersection_entail_wit_2_2 : p127_intersection_entail_wit_2_2.
Axiom proof_of_p127_intersection_entail_wit_2_3 : p127_intersection_entail_wit_2_3.
Axiom proof_of_p127_intersection_entail_wit_2_4 : p127_intersection_entail_wit_2_4.
Axiom proof_of_p127_intersection_entail_wit_3_1 : p127_intersection_entail_wit_3_1.
Axiom proof_of_p127_intersection_entail_wit_3_2 : p127_intersection_entail_wit_3_2.
Axiom proof_of_p127_intersection_entail_wit_3_3 : p127_intersection_entail_wit_3_3.
Axiom proof_of_p127_intersection_entail_wit_3_4 : p127_intersection_entail_wit_3_4.
Axiom proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Axiom proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Axiom proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Axiom proof_of_p127_intersection_return_wit_4 : p127_intersection_return_wit_4.
Axiom proof_of_p127_intersection_return_wit_5 : p127_intersection_return_wit_5.
Axiom proof_of_p127_intersection_return_wit_6 : p127_intersection_return_wit_6.
Axiom proof_of_p127_intersection_return_wit_7 : p127_intersection_return_wit_7.
Axiom proof_of_p127_intersection_return_wit_8 : p127_intersection_return_wit_8.
Axiom proof_of_p127_intersection_partial_solve_wit_1 : p127_intersection_partial_solve_wit_1.
Axiom proof_of_p127_intersection_partial_solve_wit_2 : p127_intersection_partial_solve_wit_2.
Axiom proof_of_p127_intersection_partial_solve_wit_3 : p127_intersection_partial_solve_wit_3.
Axiom proof_of_p127_intersection_partial_solve_wit_4 : p127_intersection_partial_solve_wit_4.

End VC_Correct.
