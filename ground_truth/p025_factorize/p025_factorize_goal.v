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
forall (n_pre: Z) (n0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre = n0)) (PreH3 : (2 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (problem_25_pre n0 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p025_factorize_safety_wit_2 := 
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (2 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_25_pre n0 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p025_factorize_safety_wit_3 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (2 <= n)) (PreH5 : (n <= n0)) (PreH6 : (2 <= i)) (PreH7 : (i <= n0)) (PreH8 : (0 <= size)) (PreH9 : (size < n0)) (PreH10 : (size = (Zlength (factors)))) (PreH11 : ((size + n ) <= n0)) (PreH12 : (factorize_loop_state n0 n i factors )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p025_factorize_safety_wit_4 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= n0)) (PreH7 : (2 <= i)) (PreH8 : (i <= n0)) (PreH9 : (0 <= size)) (PreH10 : (size < n0)) (PreH11 : (size = (Zlength (factors)))) (PreH12 : ((size + n ) <= n0)) (PreH13 : (factorize_loop_state n0 n i factors )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p025_factorize_safety_wit_5 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i <= (n ÷ i ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= n0)) (PreH7 : (2 <= i)) (PreH8 : (i <= n0)) (PreH9 : (0 <= size)) (PreH10 : (size < n0)) (PreH11 : (size = (Zlength (factors)))) (PreH12 : ((size + n ) <= n0)) (PreH13 : (factorize_loop_state n0 n i factors )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p025_factorize_safety_wit_6 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size)) (PreH11 : (size < n0)) (PreH12 : (size = (Zlength (factors)))) (PreH13 : ((size + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
|--
  “ ((n <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p025_factorize_safety_wit_7 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size)) (PreH11 : (size < n0)) (PreH12 : (size = (Zlength (factors)))) (PreH13 : ((size + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data 0 (size + 1 ) (app (factors) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
|--
  “ ((size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (size + 1 )) ”
.

Definition p025_factorize_safety_wit_8 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size)) (PreH11 : (size < n0)) (PreH12 : (size = (Zlength (factors)))) (PreH13 : ((size + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data 0 (size + 1 ) (app (factors) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p025_factorize_safety_wit_9 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size)) (PreH11 : (size < n0)) (PreH12 : (size = (Zlength (factors)))) (PreH13 : ((size + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data 0 (size + 1 ) (app (factors) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (size + 1 ))
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p025_factorize_safety_wit_10 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size)) (PreH11 : (size < n0)) (PreH12 : (size = (Zlength (factors)))) (PreH13 : ((size + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data 0 (size + 1 ) (app (factors) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (size + 1 ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p025_factorize_safety_wit_11 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size)) (PreH11 : (size < n0)) (PreH12 : (size = (Zlength (factors)))) (PreH13 : ((size + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data 0 (size + 1 ) (app (factors) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> (n ÷ i ))
  **  ((( &( "i" ) )) # Int  |-> (i - 1 ))
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (size + 1 ))
|--
  “ (((i - 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((i - 1 ) + 1 )) ”
.

Definition p025_factorize_safety_wit_12 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size)) (PreH11 : (size < n0)) (PreH12 : (size = (Zlength (factors)))) (PreH13 : ((size + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p025_factorize_safety_wit_13 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= n0)) (PreH7 : (2 <= i)) (PreH8 : (i <= n0)) (PreH9 : (0 <= size)) (PreH10 : (size < n0)) (PreH11 : (size = (Zlength (factors)))) (PreH12 : ((size + n ) <= n0)) (PreH13 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data 0 (size + 1 ) (app (factors) ((cons (n) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
|--
  “ ((size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (size + 1 )) ”
.

Definition p025_factorize_safety_wit_14 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= n0)) (PreH7 : (2 <= i)) (PreH8 : (i <= n0)) (PreH9 : (0 <= size)) (PreH10 : (size < n0)) (PreH11 : (size = (Zlength (factors)))) (PreH12 : ((size + n ) <= n0)) (PreH13 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data 0 (size + 1 ) (app (factors) ((cons (n) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p025_factorize_entail_wit_1 := 
(
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (2 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_25_pre n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  EX (factors: (@list Z))  (size: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= n0) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size < n0) ” 
  &&  “ (size = (Zlength (factors))) ” 
  &&  “ ((size + n_pre ) <= n0) ” 
  &&  “ (factorize_loop_state n0 n_pre 2 factors ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg retval_2 0 size factors )
  **  (IntArray.undef_seg retval_2 size n0 )
) \/
(
forall (n_pre: Z) (n0: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (n_pre = n0)) (PreH4 : (2 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (problem_25_pre n0 )) ,
  (IntArray.undef_full retval_2 n_pre )
|--
  EX (factors: (@list Z)) ,
  “ (0 = (Zlength (factors))) ” 
  &&  “ (0 = (Zlength (factors))) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= n0) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (0 <= (Zlength (factors))) ” 
  &&  “ ((Zlength (factors)) < n0) ” 
  &&  “ (((Zlength (factors)) + n_pre ) <= n0) ” 
  &&  “ (factorize_loop_state n0 n_pre 2 factors ) ”
  &&  (IntArray.seg retval_2 0 (Zlength (factors)) factors )
  **  (IntArray.undef_seg retval_2 (Zlength (factors)) n0 )
).

Definition p025_factorize_entail_wit_2_1 := 
(
forall (n0: Z) (factors_2: (@list Z)) (size_2: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size_2)) (PreH11 : (size_2 < n0)) (PreH12 : (size_2 = (Zlength (factors_2)))) (PreH13 : ((size_2 + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors_2 )) ,
  (IntArray.seg data 0 (size_2 + 1 ) (app (factors_2) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size_2 + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (size_2 + 1 ))
|--
  EX (factors: (@list Z))  (size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (2 <= (n ÷ i )) ” 
  &&  “ ((n ÷ i ) <= n0) ” 
  &&  “ (2 <= ((i - 1 ) + 1 )) ” 
  &&  “ (((i - 1 ) + 1 ) <= n0) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size < n0) ” 
  &&  “ (size = (Zlength (factors))) ” 
  &&  “ ((size + (n ÷ i ) ) <= n0) ” 
  &&  “ (factorize_loop_state n0 (n ÷ i ) ((i - 1 ) + 1 ) factors ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
) \/
(
forall (n0: Z) (factors_2: (@list Z)) (size_2: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size_2)) (PreH11 : (size_2 < n0)) (PreH12 : (size_2 = (Zlength (factors_2)))) (PreH13 : ((size_2 + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors_2 )) ,
  (IntArray.seg data 0 (size_2 + 1 ) (app (factors_2) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (size_2 + 1 ) n0 )
|--
  EX (factors: (@list Z)) ,
  “ ((size_2 + 1 ) = (Zlength (factors))) ” 
  &&  “ ((size_2 + 1 ) = (Zlength (factors))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (2 <= (n ÷ i )) ” 
  &&  “ ((n ÷ i ) <= n0) ” 
  &&  “ (2 <= ((i - 1 ) + 1 )) ” 
  &&  “ (((i - 1 ) + 1 ) <= n0) ” 
  &&  “ (0 <= (Zlength (factors))) ” 
  &&  “ ((Zlength (factors)) < n0) ” 
  &&  “ (((Zlength (factors)) + (n ÷ i ) ) <= n0) ” 
  &&  “ (factorize_loop_state n0 (n ÷ i ) ((i - 1 ) + 1 ) factors ) ”
  &&  (IntArray.seg data 0 (Zlength (factors)) factors )
  **  (IntArray.undef_seg data (Zlength (factors)) n0 )
).

Definition p025_factorize_entail_wit_2_2 := 
(
forall (n0: Z) (factors_2: (@list Z)) (size_2: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size_2)) (PreH11 : (size_2 < n0)) (PreH12 : (size_2 = (Zlength (factors_2)))) (PreH13 : ((size_2 + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors_2 )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size_2)
  **  (IntArray.seg data 0 size_2 factors_2 )
  **  (IntArray.undef_seg data size_2 n0 )
|--
  EX (factors: (@list Z))  (size: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n0) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size < n0) ” 
  &&  “ (size = (Zlength (factors))) ” 
  &&  “ ((size + n ) <= n0) ” 
  &&  “ (factorize_loop_state n0 n (i + 1 ) factors ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
) \/
(
forall (n0: Z) (factors_2: (@list Z)) (size_2: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) <> 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size_2)) (PreH11 : (size_2 < n0)) (PreH12 : (size_2 = (Zlength (factors_2)))) (PreH13 : ((size_2 + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors_2 )) ,
  (IntArray.seg data 0 size_2 factors_2 )
  **  (IntArray.undef_seg data size_2 n0 )
|--
  EX (factors: (@list Z)) ,
  “ (size_2 = (Zlength (factors))) ” 
  &&  “ (size_2 = (Zlength (factors))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n0) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n0) ” 
  &&  “ (0 <= (Zlength (factors))) ” 
  &&  “ ((Zlength (factors)) < n0) ” 
  &&  “ (((Zlength (factors)) + n ) <= n0) ” 
  &&  “ (factorize_loop_state n0 n (i + 1 ) factors ) ”
  &&  (IntArray.seg data 0 (Zlength (factors)) factors )
  **  (IntArray.undef_seg data (Zlength (factors)) n0 )
).

Definition p025_factorize_return_wit_1 := 
(
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= n0)) (PreH7 : (2 <= i)) (PreH8 : (i <= n0)) (PreH9 : (0 <= size)) (PreH10 : (size < n0)) (PreH11 : (size = (Zlength (factors)))) (PreH12 : ((size + n ) <= n0)) (PreH13 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data_2 0 (size + 1 ) (app (factors) ((cons (n) ((@nil Z))))) )
  **  (IntArray.undef_seg data_2 (size + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> (size + 1 ))
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z) ,
  “ (out <> 0) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n0) ” 
  &&  “ (problem_25_spec n0 output_l ) ”
  &&  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> output_size)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n0 )
) \/
(
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data_2: Z) (out: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= n0)) (PreH7 : (2 <= i)) (PreH8 : (i <= n0)) (PreH9 : (0 <= size)) (PreH10 : (size < n0)) (PreH11 : (size = (Zlength (factors)))) (PreH12 : ((size + n ) <= n0)) (PreH13 : (factorize_loop_state n0 n i factors )) ,
  (IntArray.seg data_2 0 (size + 1 ) (app (factors) ((cons (n) ((@nil Z))))) )
  **  (IntArray.undef_seg data_2 (size + 1 ) n0 )
|--
  EX (output_l: (@list Z)) ,
  “ ((size + 1 ) = (Zlength (output_l))) ” 
  &&  “ ((size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (Zlength (output_l))) ” 
  &&  “ ((Zlength (output_l)) <= n0) ” 
  &&  “ (problem_25_spec n0 output_l ) ”
  &&  (IntArray.seg data_2 0 (Zlength (output_l)) output_l )
  **  (IntArray.undef_seg data_2 (Zlength (output_l)) n0 )
).

Definition p025_factorize_partial_solve_wit_1 := 
forall (n_pre: Z) (n0: Z) (PreH1 : (n_pre = n0)) (PreH2 : (2 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (problem_25_pre n0 )) ,
  TT && emp 
|--
  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  emp
.

Definition p025_factorize_partial_solve_wit_2_pure := 
forall (n_pre: Z) (n0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre = n0)) (PreH3 : (2 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (problem_25_pre n0 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ”
.

Definition p025_factorize_partial_solve_wit_2_aux := 
forall (n_pre: Z) (n0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (n_pre = n0)) (PreH3 : (2 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (problem_25_pre n0 )) ,
  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
|--
  “ (n_pre >= 0) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (n_pre = n0) ” 
  &&  “ (2 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (problem_25_pre n0 ) ”
  &&  ((&((retval)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> 0)
.

Definition p025_factorize_partial_solve_wit_2 := p025_factorize_partial_solve_wit_2_pure -> p025_factorize_partial_solve_wit_2_aux.

Definition p025_factorize_partial_solve_wit_3 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : ((n % ( i ) ) = 0)) (PreH2 : (i <= (n ÷ i ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (2 <= n)) (PreH7 : (n <= n0)) (PreH8 : (2 <= i)) (PreH9 : (i <= n0)) (PreH10 : (0 <= size)) (PreH11 : (size < n0)) (PreH12 : (size = (Zlength (factors)))) (PreH13 : ((size + n ) <= n0)) (PreH14 : (factorize_loop_state n0 n i factors )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
|--
  “ ((n % ( i ) ) = 0) ” 
  &&  “ (i <= (n ÷ i )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size < n0) ” 
  &&  “ (size = (Zlength (factors))) ” 
  &&  “ ((size + n ) <= n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (((data + (size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
.

Definition p025_factorize_partial_solve_wit_4 := 
forall (n0: Z) (factors: (@list Z)) (size: Z) (i: Z) (n: Z) (data: Z) (out: Z) (PreH1 : (i > (n ÷ i ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (2 <= n)) (PreH6 : (n <= n0)) (PreH7 : (2 <= i)) (PreH8 : (i <= n0)) (PreH9 : (0 <= size)) (PreH10 : (size < n0)) (PreH11 : (size = (Zlength (factors)))) (PreH12 : ((size + n ) <= n0)) (PreH13 : (factorize_loop_state n0 n i factors )) ,
  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
  **  (IntArray.undef_seg data size n0 )
|--
  “ (i > (n ÷ i )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= n0) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (0 <= size) ” 
  &&  “ (size < n0) ” 
  &&  “ (size = (Zlength (factors))) ” 
  &&  “ ((size + n ) <= n0) ” 
  &&  “ (factorize_loop_state n0 n i factors ) ”
  &&  (((data + (size * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg data (size + 1 ) n0 )
  **  ((&((out)  # "anonymous struct 1" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "anonymous struct 1" ->ₛ "size")) # Int  |-> size)
  **  (IntArray.seg data 0 size factors )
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
Axiom proof_of_p025_factorize_return_wit_1 : p025_factorize_return_wit_1.
Axiom proof_of_p025_factorize_partial_solve_wit_1 : p025_factorize_partial_solve_wit_1.
Axiom proof_of_p025_factorize_partial_solve_wit_2_pure : p025_factorize_partial_solve_wit_2_pure.
Axiom proof_of_p025_factorize_partial_solve_wit_2 : p025_factorize_partial_solve_wit_2.
Axiom proof_of_p025_factorize_partial_solve_wit_3 : p025_factorize_partial_solve_wit_3.
Axiom proof_of_p025_factorize_partial_solve_wit_4 : p025_factorize_partial_solve_wit_4.

End VC_Correct.
