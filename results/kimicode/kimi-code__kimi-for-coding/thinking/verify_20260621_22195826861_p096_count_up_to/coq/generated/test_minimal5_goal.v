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
Require Import p096_count_up_to.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function test_minimal5 -----*)

Definition test_minimal5_safety_wit_1 := 
forall (data_pre: Z) (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.full data_pre n_pre nil )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_minimal5_safety_wit_2 := 
forall (data_pre: Z) (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (IntArray.full data_pre n_pre nil )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition test_minimal5_safety_wit_3 := 
forall (data: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_minimal5_safety_wit_4 := 
forall (data: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition test_minimal5_safety_wit_5 := 
forall (data: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_minimal5_safety_wit_6 := 
forall (data: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "isp" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition test_minimal5_safety_wit_7 := 
forall (data: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  ((( &( "isp" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_minimal5_safety_wit_8 := 
forall (data: Z) (isp: Z) (j: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data output_size n )
|--
  “ ((i <> (INT_MIN)) \/ ((Znth (j - 0 ) output_l 0) <> (-1))) ” 
  &&  “ ((Znth (j - 0 ) output_l 0) <> 0) ”
.

Definition test_minimal5_safety_wit_9 := 
forall (data: Z) (isp: Z) (j: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ ((Znth (j - 0 ) output_l 0) <= (i ÷ (Znth (j - 0 ) output_l 0) )) ” 
  &&  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> isp)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data output_size n )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition test_minimal5_safety_wit_10 := 
forall (data: Z) (isp: Z) (j: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ ((Znth (j - 0 ) output_l 0) <= (i ÷ (Znth (j - 0 ) output_l 0) )) ” 
  &&  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "isp" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data output_size n )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition test_minimal5_safety_wit_11 := 
forall (data: Z) (isp: Z) (j: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ ((Znth (j - 0 ) output_l 0) > (i ÷ (Znth (j - 0 ) output_l 0) )) ” 
  &&  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data output_size n )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition test_minimal5_safety_wit_12 := 
forall (data: Z) (isp: Z) (j: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (j >= output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition test_minimal5_safety_wit_13 := 
forall (data: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data 0 (output_size + 1 ) (app (output_l) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "data" ) )) # Ptr  |-> data)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition test_minimal5_entail_wit_1 := 
forall (data_pre: Z) (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (problem_96_pre n_pre ) ”
  &&  (IntArray.full data_pre n_pre nil )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state 2 output_l ) ”
  &&  (IntArray.seg data_pre 0 0 output_l )
  **  (IntArray.undef_seg data_pre 0 n_pre )
.

Definition test_minimal5_entail_wit_2 := 
forall (data: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (output_size <> 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
.

Definition test_minimal5_entail_wit_3 := 
forall (data: Z) (isp: Z) (j: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ ((Znth (j - 0 ) output_l_2 0) <= (i ÷ (Znth (j - 0 ) output_l_2 0) )) ” 
  &&  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= output_size) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
.

Definition test_minimal5_entail_wit_4_1 := 
forall (data: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ”
  &&  (IntArray.seg data 0 (output_size + 1 ) (app (output_l_2) ((cons (i) (nil)))) )
  **  (IntArray.undef_seg data (output_size + 1 ) n )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= n) ” 
  &&  “ ((output_size + 1 ) = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  (IntArray.seg data 0 (output_size + 1 ) output_l )
  **  (IntArray.undef_seg data (output_size + 1 ) n )
.

Definition test_minimal5_entail_wit_4_2 := 
forall (data: Z) (isp: Z) (j: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (j >= output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
.

Definition test_minimal5_entail_wit_4_3 := 
forall (data: Z) (isp: Z) (j: Z) (output_l_2: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ ((Znth (j - 0 ) output_l_2 0) > (i ÷ (Znth (j - 0 ) output_l_2 0) )) ” 
  &&  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l_2))) ” 
  &&  “ (count_up_to_state i output_l_2 ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l_2 )
  **  (IntArray.undef_seg data output_size n )
|--
  EX (output_l: (@list Z)) ,
  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state (i + 1 ) output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
.

Definition test_minimal5_return_wit_1 := 
forall (data: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
|--
  TT && emp 
.

Definition test_minimal5_partial_solve_wit_1 := 
forall (data: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (output_size = 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
|--
  “ (output_size = 0) ” 
  &&  “ (i < n) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ”
  &&  (((data + (output_size * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (output_size + 1 ) n )
  **  (IntArray.seg data 0 output_size output_l )
.

Definition test_minimal5_partial_solve_wit_2 := 
forall (data: Z) (isp: Z) (j: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
|--
  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) output_l 0))
  **  (IntArray.missing_i data j 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
.

Definition test_minimal5_partial_solve_wit_3 := 
forall (data: Z) (isp: Z) (j: Z) (output_l: (@list Z)) (output_size: Z) (n: Z) (i: Z) ,
  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (IntArray.seg data 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
|--
  “ (j < output_size) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= n) ” 
  &&  “ (output_size = (Zlength (output_l))) ” 
  &&  “ (count_up_to_state i output_l ) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= output_size) ” 
  &&  “ (0 <= isp) ” 
  &&  “ (isp <= 1) ”
  &&  (((data + (j * sizeof(INT) ) )) # Int  |-> (Znth (j - 0 ) output_l 0))
  **  (IntArray.missing_i data j 0 output_size output_l )
  **  (IntArray.undef_seg data output_size n )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_test_minimal5_safety_wit_1 : test_minimal5_safety_wit_1.
Axiom proof_of_test_minimal5_safety_wit_2 : test_minimal5_safety_wit_2.
Axiom proof_of_test_minimal5_safety_wit_3 : test_minimal5_safety_wit_3.
Axiom proof_of_test_minimal5_safety_wit_4 : test_minimal5_safety_wit_4.
Axiom proof_of_test_minimal5_safety_wit_5 : test_minimal5_safety_wit_5.
Axiom proof_of_test_minimal5_safety_wit_6 : test_minimal5_safety_wit_6.
Axiom proof_of_test_minimal5_safety_wit_7 : test_minimal5_safety_wit_7.
Axiom proof_of_test_minimal5_safety_wit_8 : test_minimal5_safety_wit_8.
Axiom proof_of_test_minimal5_safety_wit_9 : test_minimal5_safety_wit_9.
Axiom proof_of_test_minimal5_safety_wit_10 : test_minimal5_safety_wit_10.
Axiom proof_of_test_minimal5_safety_wit_11 : test_minimal5_safety_wit_11.
Axiom proof_of_test_minimal5_safety_wit_12 : test_minimal5_safety_wit_12.
Axiom proof_of_test_minimal5_safety_wit_13 : test_minimal5_safety_wit_13.
Axiom proof_of_test_minimal5_entail_wit_1 : test_minimal5_entail_wit_1.
Axiom proof_of_test_minimal5_entail_wit_2 : test_minimal5_entail_wit_2.
Axiom proof_of_test_minimal5_entail_wit_3 : test_minimal5_entail_wit_3.
Axiom proof_of_test_minimal5_entail_wit_4_1 : test_minimal5_entail_wit_4_1.
Axiom proof_of_test_minimal5_entail_wit_4_2 : test_minimal5_entail_wit_4_2.
Axiom proof_of_test_minimal5_entail_wit_4_3 : test_minimal5_entail_wit_4_3.
Axiom proof_of_test_minimal5_return_wit_1 : test_minimal5_return_wit_1.
Axiom proof_of_test_minimal5_partial_solve_wit_1 : test_minimal5_partial_solve_wit_1.
Axiom proof_of_test_minimal5_partial_solve_wit_2 : test_minimal5_partial_solve_wit_2.
Axiom proof_of_test_minimal5_partial_solve_wit_3 : test_minimal5_partial_solve_wit_3.

End VC_Correct.
