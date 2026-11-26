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
Require Import p108_count_nums.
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

(*----- Function p108_count_nums -----*)

Definition p108_count_nums_safety_wit_1 := 
forall (n_size_pre: Z) (n_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= n_size_pre) ” 
  &&  “ (n_size_pre < INT_MAX) ” 
  &&  “ (n_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_108_pre input_l ) ” 
  &&  “ (count_nums_int_range input_l ) ”
  &&  ((( &( "num" ) )) # Int  |->_)
  **  ((( &( "n_size" ) )) # Int  |-> n_size_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (IntArray.full n_pre n_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p108_count_nums_safety_wit_2 := 
forall (n_size_pre: Z) (n_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= n_size_pre) ” 
  &&  “ (n_size_pre < INT_MAX) ” 
  &&  “ (n_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_108_pre input_l ) ” 
  &&  “ (count_nums_int_range input_l ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Int  |-> 0)
  **  ((( &( "n_size" ) )) # Int  |-> n_size_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (IntArray.full n_pre n_size_pre input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p108_count_nums_safety_wit_3 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "n" ) )) # Ptr  |-> n)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p108_count_nums_safety_wit_4 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) > 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "n" ) )) # Ptr  |-> n)
|--
  “ ((num0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num0 + 1 )) ”
.

Definition p108_count_nums_safety_wit_5 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) > 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "n" ) )) # Ptr  |-> n)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p108_count_nums_safety_wit_6 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) <= 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  ((( &( "sum" ) )) # Int  |->_)
  **  (IntArray.full n n_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "n" ) )) # Ptr  |-> n)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p108_count_nums_safety_wit_7 := 
forall (input_l: (@list Z)) (n: Z) (n_size: Z) (i: Z) (num0: Z) (sum0: Z) (w0: Z) ,
  “ (0 <= w0) ” 
  &&  “ (0 <= sum0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p108_count_nums_safety_wit_8 := 
forall (input_l: (@list Z)) (n: Z) (n_size: Z) (i: Z) (num0: Z) (sum0: Z) (w0: Z) ,
  “ (w0 >= 10) ” 
  &&  “ (0 <= w0) ” 
  &&  “ (0 <= sum0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ ((sum0 + (w0 % ( 10 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum0 + (w0 % ( 10 ) ) )) ”
.

Definition p108_count_nums_safety_wit_9 := 
forall (input_l: (@list Z)) (n: Z) (n_size: Z) (i: Z) (num0: Z) (sum0: Z) (w0: Z) ,
  “ (w0 >= 10) ” 
  &&  “ (0 <= w0) ” 
  &&  “ (0 <= sum0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ ((w0 <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p108_count_nums_safety_wit_10 := 
forall (input_l: (@list Z)) (n: Z) (n_size: Z) (i: Z) (num0: Z) (sum0: Z) (w0: Z) ,
  “ (w0 >= 10) ” 
  &&  “ (0 <= w0) ” 
  &&  “ (0 <= sum0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p108_count_nums_safety_wit_11 := 
forall (input_l: (@list Z)) (n: Z) (n_size: Z) (i: Z) (num0: Z) (sum0: Z) (w0: Z) ,
  “ (w0 >= 10) ” 
  &&  “ (0 <= w0) ” 
  &&  “ (0 <= sum0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> (sum0 + (w0 % ( 10 ) ) ))
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ ((w0 <> (INT_MIN)) \/ (10 <> (-1))) ” 
  &&  “ (10 <> 0) ”
.

Definition p108_count_nums_safety_wit_12 := 
forall (input_l: (@list Z)) (n: Z) (n_size: Z) (i: Z) (num0: Z) (sum0: Z) (w0: Z) ,
  “ (w0 >= 10) ” 
  &&  “ (0 <= w0) ” 
  &&  “ (0 <= sum0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> (sum0 + (w0 % ( 10 ) ) ))
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p108_count_nums_safety_wit_13 := 
forall (input_l: (@list Z)) (w0: Z) (sum0: Z) (num0: Z) (i: Z) (n_size: Z) (n: Z) ,
  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> sum0)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ ((sum0 - w0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum0 - w0 )) ”
.

Definition p108_count_nums_safety_wit_14 := 
forall (input_l: (@list Z)) (w0: Z) (sum0: Z) (num0: Z) (i: Z) (n_size: Z) (n: Z) ,
  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> (sum0 - w0 ))
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p108_count_nums_safety_wit_15 := 
forall (input_l: (@list Z)) (w0: Z) (sum0: Z) (num0: Z) (i: Z) (n_size: Z) (n: Z) ,
  “ ((sum0 - w0 ) > 0) ” 
  &&  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> (sum0 - w0 ))
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ ((num0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num0 + 1 )) ”
.

Definition p108_count_nums_safety_wit_16 := 
forall (input_l: (@list Z)) (w0: Z) (sum0: Z) (num0: Z) (i: Z) (n_size: Z) (n: Z) ,
  “ ((sum0 - w0 ) > 0) ” 
  &&  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  ((( &( "w" ) )) # Int  |-> w0)
  **  ((( &( "sum" ) )) # Int  |-> (sum0 - w0 ))
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p108_count_nums_safety_wit_17 := 
forall (input_l: (@list Z)) (w0: Z) (sum0: Z) (num0: Z) (i: Z) (n_size: Z) (n: Z) ,
  “ ((sum0 - w0 ) <= 0) ” 
  &&  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p108_count_nums_safety_wit_18 := 
forall (input_l: (@list Z)) (w0: Z) (sum0: Z) (num0: Z) (i: Z) (n_size: Z) (n: Z) ,
  “ ((sum0 - w0 ) > 0) ” 
  &&  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  ((( &( "num" ) )) # Int  |-> (num0 + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "n" ) )) # Ptr  |-> n)
  **  (IntArray.full n n_size input_l )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p108_count_nums_safety_wit_19 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) > 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "num" ) )) # Int  |-> (num0 + 1 ))
  **  ((( &( "n" ) )) # Ptr  |-> n)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p108_count_nums_entail_wit_1 := 
forall (n_size_pre: Z) (n_pre: Z) (input_l: (@list Z)) ,
  “ (0 <= n_size_pre) ” 
  &&  “ (n_size_pre < INT_MAX) ” 
  &&  “ (n_size_pre = (Zlength (input_l))) ” 
  &&  “ (problem_108_pre input_l ) ” 
  &&  “ (count_nums_int_range input_l ) ”
  &&  (IntArray.full n_pre n_size_pre input_l )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_size_pre) ” 
  &&  “ (n_size_pre < INT_MAX) ” 
  &&  “ (count_nums_prefix 0 input_l 0 ) ”
  &&  (IntArray.full n_pre n_size_pre input_l )
.

Definition p108_count_nums_entail_wit_2 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) (retval: Z) ,
  “ (retval = (Zabs ((Znth i input_l 0)))) ” 
  &&  “ ((Znth i input_l 0) <= 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  (IntArray.full n n_size input_l )
.

Definition p108_count_nums_entail_wit_3 := 
forall (input_l: (@list Z)) (n: Z) (n_size: Z) (i: Z) (sum0: Z) (w0: Z) ,
  “ (w0 >= 10) ” 
  &&  “ (0 <= w0) ” 
  &&  “ (0 <= sum0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ (0 <= (w0 ÷ 10 )) ” 
  &&  “ (0 <= (sum0 + (w0 % ( 10 ) ) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  (IntArray.full n n_size input_l )
.

Definition p108_count_nums_entail_wit_4 := 
forall (input_l: (@list Z)) (n: Z) (n_size: Z) (i: Z) (sum0: Z) (w0: Z) ,
  “ (w0 < 10) ” 
  &&  “ (0 <= w0) ” 
  &&  “ (0 <= sum0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  (IntArray.full n n_size input_l )
.

Definition p108_count_nums_entail_wit_5_1 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) > 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix (i + 1 ) input_l (num0 + 1 ) ) ”
  &&  (IntArray.full n n_size input_l )
.

Definition p108_count_nums_entail_wit_5_2 := 
forall (input_l: (@list Z)) (w0: Z) (sum0: Z) (num0: Z) (i: Z) (n_size: Z) (n: Z) ,
  “ ((sum0 - w0 ) > 0) ” 
  &&  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix (i + 1 ) input_l (num0 + 1 ) ) ”
  &&  (IntArray.full n n_size input_l )
.

Definition p108_count_nums_entail_wit_5_3 := 
forall (input_l: (@list Z)) (w0: Z) (sum0: Z) (num0: Z) (i: Z) (n_size: Z) (n: Z) ,
  “ ((sum0 - w0 ) <= 0) ” 
  &&  “ (w0 < 10) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (0 <= sum0) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix (i + 1 ) input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
.

Definition p108_count_nums_return_wit_1 := 
forall (n_size_pre: Z) (n_pre: Z) (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ (i >= n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ (problem_108_spec input_l num0 ) ”
  &&  (IntArray.full n_pre n_size_pre input_l )
.

Definition p108_count_nums_partial_solve_wit_1 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (((n + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i n i 0 n_size input_l )
.

Definition p108_count_nums_partial_solve_wit_2 := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) <= 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ ((Znth i input_l 0) <= 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (((n + (i * sizeof(INT) ) )) # Int  |-> (Znth i input_l 0))
  **  (IntArray.missing_i n i 0 n_size input_l )
.

Definition p108_count_nums_partial_solve_wit_3_pure := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) <= 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n_size" ) )) # Int  |-> n_size)
  **  ((( &( "num" ) )) # Int  |-> num0)
  **  ((( &( "n" ) )) # Ptr  |-> n)
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ”
.

Definition p108_count_nums_partial_solve_wit_3_aux := 
forall (input_l: (@list Z)) (n: Z) (num0: Z) (n_size: Z) (i: Z) ,
  “ ((Znth i input_l 0) <= 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
|--
  “ ((Znth i input_l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i input_l 0)) ” 
  &&  “ ((Znth i input_l 0) <= 0) ” 
  &&  “ (i < n_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_size) ” 
  &&  “ (n_size < INT_MAX) ” 
  &&  “ (count_nums_prefix i input_l num0 ) ”
  &&  (IntArray.full n n_size input_l )
.

Definition p108_count_nums_partial_solve_wit_3 := p108_count_nums_partial_solve_wit_3_pure -> p108_count_nums_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_abs_safety_wit_1 : abs_safety_wit_1.
Axiom proof_of_abs_safety_wit_2 : abs_safety_wit_2.
Axiom proof_of_abs_return_wit_1 : abs_return_wit_1.
Axiom proof_of_abs_return_wit_2 : abs_return_wit_2.
Axiom proof_of_p108_count_nums_safety_wit_1 : p108_count_nums_safety_wit_1.
Axiom proof_of_p108_count_nums_safety_wit_2 : p108_count_nums_safety_wit_2.
Axiom proof_of_p108_count_nums_safety_wit_3 : p108_count_nums_safety_wit_3.
Axiom proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Axiom proof_of_p108_count_nums_safety_wit_5 : p108_count_nums_safety_wit_5.
Axiom proof_of_p108_count_nums_safety_wit_6 : p108_count_nums_safety_wit_6.
Axiom proof_of_p108_count_nums_safety_wit_7 : p108_count_nums_safety_wit_7.
Axiom proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Axiom proof_of_p108_count_nums_safety_wit_9 : p108_count_nums_safety_wit_9.
Axiom proof_of_p108_count_nums_safety_wit_10 : p108_count_nums_safety_wit_10.
Axiom proof_of_p108_count_nums_safety_wit_11 : p108_count_nums_safety_wit_11.
Axiom proof_of_p108_count_nums_safety_wit_12 : p108_count_nums_safety_wit_12.
Axiom proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Axiom proof_of_p108_count_nums_safety_wit_14 : p108_count_nums_safety_wit_14.
Axiom proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Axiom proof_of_p108_count_nums_safety_wit_16 : p108_count_nums_safety_wit_16.
Axiom proof_of_p108_count_nums_safety_wit_17 : p108_count_nums_safety_wit_17.
Axiom proof_of_p108_count_nums_safety_wit_18 : p108_count_nums_safety_wit_18.
Axiom proof_of_p108_count_nums_safety_wit_19 : p108_count_nums_safety_wit_19.
Axiom proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Axiom proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Axiom proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Axiom proof_of_p108_count_nums_entail_wit_4 : p108_count_nums_entail_wit_4.
Axiom proof_of_p108_count_nums_entail_wit_5_1 : p108_count_nums_entail_wit_5_1.
Axiom proof_of_p108_count_nums_entail_wit_5_2 : p108_count_nums_entail_wit_5_2.
Axiom proof_of_p108_count_nums_entail_wit_5_3 : p108_count_nums_entail_wit_5_3.
Axiom proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Axiom proof_of_p108_count_nums_partial_solve_wit_1 : p108_count_nums_partial_solve_wit_1.
Axiom proof_of_p108_count_nums_partial_solve_wit_2 : p108_count_nums_partial_solve_wit_2.
Axiom proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Axiom proof_of_p108_count_nums_partial_solve_wit_3 : p108_count_nums_partial_solve_wit_3.

End VC_Correct.
