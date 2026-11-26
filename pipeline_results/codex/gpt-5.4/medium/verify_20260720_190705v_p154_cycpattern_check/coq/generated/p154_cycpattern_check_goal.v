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
Require Import p154_cycpattern_check.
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

(*----- Function p154_cycpattern_check -----*)

Definition p154_cycpattern_check_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p154_cycpattern_check_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 > retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p154_cycpattern_check_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <= retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ”
  &&  ((( &( "found" ) )) # Int  |->_)
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p154_cycpattern_check_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <= retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ”
  &&  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "found" ) )) # Int  |-> 0)
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p154_cycpattern_check_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift >= m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (found = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (found = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift >= m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (found = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (found = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_10 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift >= m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_11 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_12 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) (retval: Z) ,
  “ (RotationOccursAtShiftRet la lb shift retval ) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_13 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ (RotationOccursAtShiftRet la lb shift retval ) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_14 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ (RotationOccursAtShiftRet la lb shift retval ) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ ((shift + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (shift + 1 )) ”
.

Definition p154_cycpattern_check_safety_wit_15 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ (RotationOccursAtShiftRet la lb shift retval ) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> 1)
|--
  “ ((shift + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (shift + 1 )) ”
.

Definition p154_cycpattern_check_entail_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <= retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (la) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (lb) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
|--
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < 0)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (0 = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < 0)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (0 = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < 0)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (0 = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < 0)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
.

Definition p154_cycpattern_check_entail_wit_2_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness_2: Z) (shift: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ (RotationOccursAtShiftRet la lb shift retval ) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness_2) ” 
  &&  “ (witness_2 < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness_2 ) ” 
  &&  “ (0 <= witness_2) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness_2 <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < (shift + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (1 = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (shift + 1 ))) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < (shift + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (1 = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (shift + 1 ))) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < (shift + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (1 = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (shift + 1 ))) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < (shift + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (1 = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (shift + 1 ))) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
.

Definition p154_cycpattern_check_entail_wit_2_2 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness_2: Z) (shift: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ (RotationOccursAtShiftRet la lb shift retval ) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness_2) ” 
  &&  “ (witness_2 < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness_2 ) ” 
  &&  “ (0 <= witness_2) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness_2 <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < (shift + 1 )) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (found = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (shift + 1 ))) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < (shift + 1 )) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (shift + 1 ))) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < (shift + 1 )) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (found = 0) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (shift + 1 ))) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
  ||
  (EX (witness: Z) ,
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < (shift + 1 )) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (witness = (-1)) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < (shift + 1 ))) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) ))
.

Definition p154_cycpattern_check_return_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift >= m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_3: Z) , ((((0 <= k_3) /\ (k_3 < shift)) /\ (RotationOccursAtShift la lb k_3 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ (CycpatternCheckRet la lb found ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
.

Definition p154_cycpattern_check_return_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 > retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
|--
  “ (CycpatternCheckRet la lb 0 ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
.

Definition p154_cycpattern_check_return_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
|--
  “ (CycpatternCheckRet la lb 1 ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
.

Definition p154_cycpattern_check_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (la) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (lb) (0)) <> 0)) ”
  &&  ((( &( "n0" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (la) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (lb) (0)) <> 0)) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (la) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (lb) (0)) <> 0)) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
.

Definition p154_cycpattern_check_partial_solve_wit_1 := p154_cycpattern_check_partial_solve_wit_1_pure -> p154_cycpattern_check_partial_solve_wit_1_aux.

Definition p154_cycpattern_check_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (la) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (lb) (0)) <> 0)) ”
  &&  ((( &( "m0" ) )) # Int  |->_)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (lb) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (la) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (lb) (0)) <> 0)) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (la) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (lb) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
.

Definition p154_cycpattern_check_partial_solve_wit_2 := p154_cycpattern_check_partial_solve_wit_2_pure -> p154_cycpattern_check_partial_solve_wit_2_aux.

Definition p154_cycpattern_check_partial_solve_wit_3_pure := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (la) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_5: Z) , ((((0 <= k_5) /\ (k_5 < shift)) /\ (RotationOccursAtShift la lb k_5 )) -> (witness <> (-1))) ”
  &&  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift < m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (n: Z) (lb: (@list Z)) (la: (@list Z)) (found: Z) (witness: Z) (shift: Z) ,
  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (la) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_5: Z) , ((((0 <= k_5) /\ (k_5 < shift)) /\ (RotationOccursAtShift la lb k_5 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
|--
  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift < m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (la) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (lb) (0)) <> 0)) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (la)) = n) ” 
  &&  “ ((Zlength (lb)) = m) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (la) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (lb) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ ((-1) <= witness) ” 
  &&  “ (witness < shift) ” 
  &&  “ (0 <= found) ” 
  &&  “ (found <= 1) ” 
  &&  “ (RotationOccursAtShift la lb witness ) ” 
  &&  “ (0 <= witness) ” 
  &&  “ (found = 1) ” 
  &&  “ forall (k_5: Z) , ((((0 <= k_5) /\ (k_5 < shift)) /\ (RotationOccursAtShift la lb k_5 )) -> (witness <> (-1))) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (la) ((cons (0) (nil)))) )
  **  (CharArray.full b_pre (m + 1 ) (app (lb) ((cons (0) (nil)))) )
.

Definition p154_cycpattern_check_partial_solve_wit_3 := p154_cycpattern_check_partial_solve_wit_3_pure -> p154_cycpattern_check_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p154_cycpattern_check_safety_wit_1 : p154_cycpattern_check_safety_wit_1.
Axiom proof_of_p154_cycpattern_check_safety_wit_2 : p154_cycpattern_check_safety_wit_2.
Axiom proof_of_p154_cycpattern_check_safety_wit_3 : p154_cycpattern_check_safety_wit_3.
Axiom proof_of_p154_cycpattern_check_safety_wit_4 : p154_cycpattern_check_safety_wit_4.
Axiom proof_of_p154_cycpattern_check_safety_wit_5 : p154_cycpattern_check_safety_wit_5.
Axiom proof_of_p154_cycpattern_check_safety_wit_6 : p154_cycpattern_check_safety_wit_6.
Axiom proof_of_p154_cycpattern_check_safety_wit_7 : p154_cycpattern_check_safety_wit_7.
Axiom proof_of_p154_cycpattern_check_safety_wit_8 : p154_cycpattern_check_safety_wit_8.
Axiom proof_of_p154_cycpattern_check_safety_wit_9 : p154_cycpattern_check_safety_wit_9.
Axiom proof_of_p154_cycpattern_check_safety_wit_10 : p154_cycpattern_check_safety_wit_10.
Axiom proof_of_p154_cycpattern_check_safety_wit_11 : p154_cycpattern_check_safety_wit_11.
Axiom proof_of_p154_cycpattern_check_safety_wit_12 : p154_cycpattern_check_safety_wit_12.
Axiom proof_of_p154_cycpattern_check_safety_wit_13 : p154_cycpattern_check_safety_wit_13.
Axiom proof_of_p154_cycpattern_check_safety_wit_14 : p154_cycpattern_check_safety_wit_14.
Axiom proof_of_p154_cycpattern_check_safety_wit_15 : p154_cycpattern_check_safety_wit_15.
Axiom proof_of_p154_cycpattern_check_entail_wit_1 : p154_cycpattern_check_entail_wit_1.
Axiom proof_of_p154_cycpattern_check_entail_wit_2_1 : p154_cycpattern_check_entail_wit_2_1.
Axiom proof_of_p154_cycpattern_check_entail_wit_2_2 : p154_cycpattern_check_entail_wit_2_2.
Axiom proof_of_p154_cycpattern_check_return_wit_1 : p154_cycpattern_check_return_wit_1.
Axiom proof_of_p154_cycpattern_check_return_wit_2 : p154_cycpattern_check_return_wit_2.
Axiom proof_of_p154_cycpattern_check_return_wit_3 : p154_cycpattern_check_return_wit_3.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_1_pure : p154_cycpattern_check_partial_solve_wit_1_pure.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_1 : p154_cycpattern_check_partial_solve_wit_1.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_2_pure : p154_cycpattern_check_partial_solve_wit_2_pure.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_2 : p154_cycpattern_check_partial_solve_wit_2.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_3_pure : p154_cycpattern_check_partial_solve_wit_3_pure.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_3 : p154_cycpattern_check_partial_solve_wit_3.

End VC_Correct.
