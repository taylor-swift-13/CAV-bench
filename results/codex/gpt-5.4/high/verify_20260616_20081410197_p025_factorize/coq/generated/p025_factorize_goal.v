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
Require Import p025_factorize.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p025_factorize -----*)

Definition p025_factorize_safety_wit_1 := 
forall (n_pre: Z) (n0: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p025_factorize_safety_wit_2 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p025_factorize_safety_wit_3 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p025_factorize_safety_wit_4 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p025_factorize_safety_wit_5 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p025_factorize_safety_wit_6 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p025_factorize_safety_wit_7 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (IntArray.seg data 0 (out_size + 1 ) (app (factors) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p025_factorize_safety_wit_8 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (IntArray.seg data 0 (out_size + 1 ) (app (factors) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p025_factorize_safety_wit_9 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (IntArray.seg data 0 (out_size + 1 ) (app (factors) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p025_factorize_safety_wit_10 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (IntArray.seg data 0 (out_size + 1 ) (app (factors) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p025_factorize_safety_wit_11 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) <> 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p025_factorize_safety_wit_12 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (IntArray.seg data 0 (out_size + 1 ) (app (factors) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size + 1 ))
  **  ((( &( "i" ) )) # Int  |-> (i - 1 ))
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
|--
  “ (((i - 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - 1 ) + 1 )) ”
.

Definition p025_factorize_safety_wit_13 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i > (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (IntArray.seg data 0 (out_size + 1 ) (app (factors) ((cons (n) (nil)))) )
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ ((out_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_size + 1 )) ”
.

Definition p025_factorize_safety_wit_14 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i > (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (IntArray.seg data 0 (out_size + 1 ) (app (factors) ((cons (n) (nil)))) )
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p025_factorize_entail_wit_1 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (factors: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n_pre 2 factors ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg retval_2 0 out_size factors )
  **  (IntArray.undef_seg retval_2 out_size n0 )
.

Definition p025_factorize_entail_wit_2_1 := 
forall (n0: Z) (n: Z) (i: Z) (factors_2: (@list Z)) (out_size_2: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (out_size_2 = (Zlength (factors_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors_2 ) ”
  &&  (IntArray.seg data 0 (out_size_2 + 1 ) (app (factors_2) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (out_size_2 + 1 ) n0 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
|--
  EX (factors: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 (n ÷ i ) ((i - 1 ) + 1 ) factors ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
.

Definition p025_factorize_entail_wit_2_2 := 
forall (n0: Z) (n: Z) (i: Z) (factors_2: (@list Z)) (out_size_2: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) <> 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (out_size_2 = (Zlength (factors_2))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntArray.seg data 0 out_size_2 factors_2 )
  **  (IntArray.undef_seg data out_size_2 n0 )
|--
  EX (factors: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n (i + 1 ) factors ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
.

Definition p025_factorize_entail_wit_3 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size_2: Z) (out_data_2: Z) (data: Z) (out: Z) ,
  “ (i > (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (out_size_2 = (Zlength (factors))) ” 
  &&  “ (0 <= out_size_2) ” 
  &&  “ (out_size_2 < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (IntArray.seg data 0 (out_size_2 + 1 ) (app (factors) ((cons (n) (nil)))) )
  **  (IntArray.undef_seg data (out_size_2 + 1 ) n0 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1 ))
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  EX (output_l: (@list Z))  (out_size: Z)  (out_data: Z) ,
  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (output_l))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n0) ” 
  &&  “ (problem_25_spec n0 output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data 0 out_size output_l )
  **  (IntArray.undef_seg data out_size n0 )
.

Definition p025_factorize_return_wit_1 := 
forall (n0: Z) (output_l_2: (@list Z)) (out: Z) (data_2: Z) (out_data: Z) (out_size: Z) ,
  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 = out_data) ” 
  &&  “ (out_size = (Zlength (output_l_2))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size <= n0) ” 
  &&  “ (problem_25_spec n0 output_l_2 ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data_2 0 out_size output_l_2 )
  **  (IntArray.undef_seg data_2 out_size n0 )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n0) ” 
  &&  “ (problem_25_spec n0 output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n0 )
.

Definition p025_factorize_partial_solve_wit_1 := 
forall (n_pre: Z) (n0: Z) ,
  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  emp
|--
  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  emp
.

Definition p025_factorize_partial_solve_wit_2_pure := 
forall (n_pre: Z) (n0: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p025_factorize_partial_solve_wit_2_aux := 
forall (n_pre: Z) (n0: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p025_factorize_partial_solve_wit_2 := p025_factorize_partial_solve_wit_2_pure -> p025_factorize_partial_solve_wit_2_aux.

Definition p025_factorize_partial_solve_wit_3 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
|--
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data 0 out_size factors )
.

Definition p025_factorize_partial_solve_wit_4 := 
forall (n0: Z) (n: Z) (i: Z) (factors: (@list Z)) (out_size: Z) (out_data: Z) (data: Z) (out: Z) ,
  “ (i > (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data 0 out_size factors )
  **  (IntArray.undef_seg data out_size n0 )
|--
  “ (i > (n ÷ i )) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (out_size = (Zlength (factors))) ” 
  &&  “ (0 <= out_size) ” 
  &&  “ (out_size < n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (((data + (out_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_size + 1 ) n0 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntArray.seg data 0 out_size factors )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p025_factorize_safety_wit_1 : p025_factorize_safety_wit_1.
Axiom proof_of_p025_factorize_safety_wit_2 : p025_factorize_safety_wit_2.
Axiom proof_of_p025_factorize_safety_wit_3 : p025_factorize_safety_wit_3.
Axiom proof_of_p025_factorize_safety_wit_4 : p025_factorize_safety_wit_4.
Axiom proof_of_p025_factorize_safety_wit_5 : p025_factorize_safety_wit_5.
Axiom proof_of_p025_factorize_safety_wit_6 : p025_factorize_safety_wit_6.
Axiom proof_of_p025_factorize_safety_wit_7 : p025_factorize_safety_wit_7.
Axiom proof_of_p025_factorize_safety_wit_8 : p025_factorize_safety_wit_8.
Axiom proof_of_p025_factorize_safety_wit_9 : p025_factorize_safety_wit_9.
Axiom proof_of_p025_factorize_safety_wit_10 : p025_factorize_safety_wit_10.
Axiom proof_of_p025_factorize_safety_wit_11 : p025_factorize_safety_wit_11.
Axiom proof_of_p025_factorize_safety_wit_12 : p025_factorize_safety_wit_12.
Axiom proof_of_p025_factorize_safety_wit_13 : p025_factorize_safety_wit_13.
Axiom proof_of_p025_factorize_safety_wit_14 : p025_factorize_safety_wit_14.
Axiom proof_of_p025_factorize_entail_wit_1 : p025_factorize_entail_wit_1.
Axiom proof_of_p025_factorize_entail_wit_2_1 : p025_factorize_entail_wit_2_1.
Axiom proof_of_p025_factorize_entail_wit_2_2 : p025_factorize_entail_wit_2_2.
Axiom proof_of_p025_factorize_entail_wit_3 : p025_factorize_entail_wit_3.
Axiom proof_of_p025_factorize_return_wit_1 : p025_factorize_return_wit_1.
Axiom proof_of_p025_factorize_partial_solve_wit_1 : p025_factorize_partial_solve_wit_1.
Axiom proof_of_p025_factorize_partial_solve_wit_2_pure : p025_factorize_partial_solve_wit_2_pure.
Axiom proof_of_p025_factorize_partial_solve_wit_2 : p025_factorize_partial_solve_wit_2.
Axiom proof_of_p025_factorize_partial_solve_wit_3 : p025_factorize_partial_solve_wit_3.
Axiom proof_of_p025_factorize_partial_solve_wit_4 : p025_factorize_partial_solve_wit_4.

End VC_Correct.
