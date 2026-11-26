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
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p057_monotonic -----*)

Definition p057_monotonic_safety_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (PreH1 : (1 <= l_size_pre)) (PreH2 : (l_size_pre < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "decr" ) )) # Int  |->_)
  **  ((( &( "incr" ) )) # Int  |->_)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p057_monotonic_safety_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (PreH1 : (1 <= l_size_pre)) (PreH2 : (l_size_pre < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "decr" ) )) # Int  |->_)
  **  ((( &( "incr" ) )) # Int  |-> 0)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p057_monotonic_safety_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (PreH1 : (1 <= l_size_pre)) (PreH2 : (l_size_pre < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "decr" ) )) # Int  |-> 0)
  **  ((( &( "incr" ) )) # Int  |-> 0)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p057_monotonic_safety_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (1 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i <= l_size_pre)) (PreH6 : (0 <= incr)) (PreH7 : (incr <= 1)) (PreH8 : (0 <= decr)) (PreH9 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p057_monotonic_safety_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (1 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i <= l_size_pre)) (PreH6 : (0 <= incr)) (PreH7 : (incr <= 1)) (PreH8 : (0 <= decr)) (PreH9 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p057_monotonic_safety_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x > x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p057_monotonic_safety_wit_7 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x <= x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p057_monotonic_safety_wit_8 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x > x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> 1)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p057_monotonic_safety_wit_9 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x > x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> 1)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p057_monotonic_safety_wit_10 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x <= x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p057_monotonic_safety_wit_11 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 < x_4)) (PreH2 : (x > x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> 1)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p057_monotonic_safety_wit_12 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 < x_4)) (PreH2 : (x <= x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p057_monotonic_safety_wit_13 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 < x_4)) (PreH2 : (x > x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> 1)
  **  ((( &( "decr" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p057_monotonic_safety_wit_14 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 < x_4)) (PreH2 : (x <= x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p057_monotonic_safety_wit_15 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 >= x_4)) (PreH2 : (x > x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> 1)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p057_monotonic_safety_wit_16 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 >= x_4)) (PreH2 : (x <= x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
  **  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p057_monotonic_safety_wit_17 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : (i >= l_size_pre)) (PreH2 : (1 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i <= l_size_pre)) (PreH6 : (0 <= incr)) (PreH7 : (incr <= 1)) (PreH8 : (0 <= decr)) (PreH9 : (decr <= 1)) ,
  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
  **  (IntArray.full_shape l_pre l_size_pre )
|--
  “ ((incr + decr ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (incr + decr )) ”
.

Definition p057_monotonic_safety_wit_18 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : (i >= l_size_pre)) (PreH2 : (1 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i <= l_size_pre)) (PreH6 : (0 <= incr)) (PreH7 : (incr <= 1)) (PreH8 : (0 <= decr)) (PreH9 : (decr <= 1)) ,
  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
  **  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p057_monotonic_safety_wit_19 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : ((incr + decr ) = 2)) (PreH2 : (i >= l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
  **  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p057_monotonic_safety_wit_20 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : ((incr + decr ) <> 2)) (PreH2 : (i >= l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  ((( &( "l" ) )) # Ptr  |-> l_pre)
  **  ((( &( "l_size" ) )) # Int  |-> l_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "incr" ) )) # Int  |-> incr)
  **  ((( &( "decr" ) )) # Int  |-> decr)
  **  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p057_monotonic_entail_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (PreH1 : (1 <= l_size_pre)) (PreH2 : (l_size_pre < INT_MAX)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= l_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ”
  &&  (IntArray.full_shape l_pre l_size_pre )
.

Definition p057_monotonic_entail_wit_2_1 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 < x_4)) (PreH2 : (x > x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ”
  &&  (IntArray.full_shape l_pre l_size_pre )
.

Definition p057_monotonic_entail_wit_2_2 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 < x_4)) (PreH2 : (x <= x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= incr) ” 
  &&  “ (incr <= 1) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ”
  &&  (IntArray.full_shape l_pre l_size_pre )
.

Definition p057_monotonic_entail_wit_2_3 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 >= x_4)) (PreH2 : (x > x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= decr) ” 
  &&  “ (decr <= 1) ”
  &&  (IntArray.full_shape l_pre l_size_pre )
.

Definition p057_monotonic_entail_wit_2_4 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (x_3: Z) (x_4: Z) (PreH1 : (x_3 >= x_4)) (PreH2 : (x <= x_2)) (PreH3 : (i < l_size_pre)) (PreH4 : (1 <= l_size_pre)) (PreH5 : (l_size_pre < INT_MAX)) (PreH6 : (1 <= i)) (PreH7 : (i <= l_size_pre)) (PreH8 : (0 <= incr)) (PreH9 : (incr <= 1)) (PreH10 : (0 <= decr)) (PreH11 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= l_size_pre) ” 
  &&  “ (0 <= incr) ” 
  &&  “ (incr <= 1) ” 
  &&  “ (0 <= decr) ” 
  &&  “ (decr <= 1) ”
  &&  (IntArray.full_shape l_pre l_size_pre )
.

Definition p057_monotonic_return_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : ((incr + decr ) <> 2)) (PreH2 : (i >= l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (1 = 1) ”
  &&  (IntArray.full_shape l_pre l_size_pre )
.

Definition p057_monotonic_return_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : ((incr + decr ) = 2)) (PreH2 : (i >= l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  “ (0 = 0) ”
  &&  (IntArray.full_shape l_pre l_size_pre )
.

Definition p057_monotonic_partial_solve_wit_1 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (1 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i <= l_size_pre)) (PreH6 : (0 <= incr)) (PreH7 : (incr <= 1)) (PreH8 : (0 <= decr)) (PreH9 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  EX (x: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= incr) ” 
  &&  “ (incr <= 1) ” 
  &&  “ (0 <= decr) ” 
  &&  “ (decr <= 1) ”
  &&  (((l_pre + (i * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape l_pre i 0 l_size_pre )
.

Definition p057_monotonic_partial_solve_wit_2 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (PreH1 : (i < l_size_pre)) (PreH2 : (1 <= l_size_pre)) (PreH3 : (l_size_pre < INT_MAX)) (PreH4 : (1 <= i)) (PreH5 : (i <= l_size_pre)) (PreH6 : (0 <= incr)) (PreH7 : (incr <= 1)) (PreH8 : (0 <= decr)) (PreH9 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  EX (x: Z) ,
  “ (i < l_size_pre) ” 
  &&  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= incr) ” 
  &&  “ (incr <= 1) ” 
  &&  “ (0 <= decr) ” 
  &&  “ (decr <= 1) ”
  &&  (((l_pre + ((i - 1 ) * sizeof(INT)))) # Int  |-> x)
  **  (IntArray.missing_i_shape l_pre (i - 1 ) 0 l_size_pre )
.

Definition p057_monotonic_partial_solve_wit_3 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x > x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  EX (x_3: Z) ,
  “ (x > x_2) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= incr) ” 
  &&  “ (incr <= 1) ” 
  &&  “ (0 <= decr) ” 
  &&  “ (decr <= 1) ”
  &&  (((l_pre + (i * sizeof(INT)))) # Int  |-> x_3)
  **  (IntArray.missing_i_shape l_pre i 0 l_size_pre )
.

Definition p057_monotonic_partial_solve_wit_4 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x <= x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  EX (x_3: Z) ,
  “ (x <= x_2) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= incr) ” 
  &&  “ (incr <= 1) ” 
  &&  “ (0 <= decr) ” 
  &&  “ (decr <= 1) ”
  &&  (((l_pre + (i * sizeof(INT)))) # Int  |-> x_3)
  **  (IntArray.missing_i_shape l_pre i 0 l_size_pre )
.

Definition p057_monotonic_partial_solve_wit_5 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x > x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  EX (x_3: Z) ,
  “ (x > x_2) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= incr) ” 
  &&  “ (incr <= 1) ” 
  &&  “ (0 <= decr) ” 
  &&  “ (decr <= 1) ”
  &&  (((l_pre + ((i - 1 ) * sizeof(INT)))) # Int  |-> x_3)
  **  (IntArray.missing_i_shape l_pre (i - 1 ) 0 l_size_pre )
.

Definition p057_monotonic_partial_solve_wit_6 := 
forall (l_size_pre: Z) (l_pre: Z) (decr: Z) (incr: Z) (i: Z) (x: Z) (x_2: Z) (PreH1 : (x <= x_2)) (PreH2 : (i < l_size_pre)) (PreH3 : (1 <= l_size_pre)) (PreH4 : (l_size_pre < INT_MAX)) (PreH5 : (1 <= i)) (PreH6 : (i <= l_size_pre)) (PreH7 : (0 <= incr)) (PreH8 : (incr <= 1)) (PreH9 : (0 <= decr)) (PreH10 : (decr <= 1)) ,
  (IntArray.full_shape l_pre l_size_pre )
|--
  EX (x_3: Z) ,
  “ (x <= x_2) ” 
  &&  “ (i < l_size_pre) ” 
  &&  “ (1 <= l_size_pre) ” 
  &&  “ (l_size_pre < INT_MAX) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= l_size_pre) ” 
  &&  “ (0 <= incr) ” 
  &&  “ (incr <= 1) ” 
  &&  “ (0 <= decr) ” 
  &&  “ (decr <= 1) ”
  &&  (((l_pre + ((i - 1 ) * sizeof(INT)))) # Int  |-> x_3)
  **  (IntArray.missing_i_shape l_pre (i - 1 ) 0 l_size_pre )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p057_monotonic_safety_wit_1 : p057_monotonic_safety_wit_1.
Axiom proof_of_p057_monotonic_safety_wit_2 : p057_monotonic_safety_wit_2.
Axiom proof_of_p057_monotonic_safety_wit_3 : p057_monotonic_safety_wit_3.
Axiom proof_of_p057_monotonic_safety_wit_4 : p057_monotonic_safety_wit_4.
Axiom proof_of_p057_monotonic_safety_wit_5 : p057_monotonic_safety_wit_5.
Axiom proof_of_p057_monotonic_safety_wit_6 : p057_monotonic_safety_wit_6.
Axiom proof_of_p057_monotonic_safety_wit_7 : p057_monotonic_safety_wit_7.
Axiom proof_of_p057_monotonic_safety_wit_8 : p057_monotonic_safety_wit_8.
Axiom proof_of_p057_monotonic_safety_wit_9 : p057_monotonic_safety_wit_9.
Axiom proof_of_p057_monotonic_safety_wit_10 : p057_monotonic_safety_wit_10.
Axiom proof_of_p057_monotonic_safety_wit_11 : p057_monotonic_safety_wit_11.
Axiom proof_of_p057_monotonic_safety_wit_12 : p057_monotonic_safety_wit_12.
Axiom proof_of_p057_monotonic_safety_wit_13 : p057_monotonic_safety_wit_13.
Axiom proof_of_p057_monotonic_safety_wit_14 : p057_monotonic_safety_wit_14.
Axiom proof_of_p057_monotonic_safety_wit_15 : p057_monotonic_safety_wit_15.
Axiom proof_of_p057_monotonic_safety_wit_16 : p057_monotonic_safety_wit_16.
Axiom proof_of_p057_monotonic_safety_wit_17 : p057_monotonic_safety_wit_17.
Axiom proof_of_p057_monotonic_safety_wit_18 : p057_monotonic_safety_wit_18.
Axiom proof_of_p057_monotonic_safety_wit_19 : p057_monotonic_safety_wit_19.
Axiom proof_of_p057_monotonic_safety_wit_20 : p057_monotonic_safety_wit_20.
Axiom proof_of_p057_monotonic_entail_wit_1 : p057_monotonic_entail_wit_1.
Axiom proof_of_p057_monotonic_entail_wit_2_1 : p057_monotonic_entail_wit_2_1.
Axiom proof_of_p057_monotonic_entail_wit_2_2 : p057_monotonic_entail_wit_2_2.
Axiom proof_of_p057_monotonic_entail_wit_2_3 : p057_monotonic_entail_wit_2_3.
Axiom proof_of_p057_monotonic_entail_wit_2_4 : p057_monotonic_entail_wit_2_4.
Axiom proof_of_p057_monotonic_return_wit_1 : p057_monotonic_return_wit_1.
Axiom proof_of_p057_monotonic_return_wit_2 : p057_monotonic_return_wit_2.
Axiom proof_of_p057_monotonic_partial_solve_wit_1 : p057_monotonic_partial_solve_wit_1.
Axiom proof_of_p057_monotonic_partial_solve_wit_2 : p057_monotonic_partial_solve_wit_2.
Axiom proof_of_p057_monotonic_partial_solve_wit_3 : p057_monotonic_partial_solve_wit_3.
Axiom proof_of_p057_monotonic_partial_solve_wit_4 : p057_monotonic_partial_solve_wit_4.
Axiom proof_of_p057_monotonic_partial_solve_wit_5 : p057_monotonic_partial_solve_wit_5.
Axiom proof_of_p057_monotonic_partial_solve_wit_6 : p057_monotonic_partial_solve_wit_6.

End VC_Correct.
