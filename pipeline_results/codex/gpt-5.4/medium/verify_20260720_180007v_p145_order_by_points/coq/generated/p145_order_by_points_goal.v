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
Require Import Coq.Sorting.Permutation.
Require Import p145_order_by_points.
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

(*----- Function abs -----*)

(*----- Function signed_digit_score -----*)

(*----- Function copy_int_array -----*)

Definition copy_int_array_safety_wit_1 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "src" ) )) # Ptr  |-> src_pre)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_pre)
  **  (IntArray.undef_full dest_pre n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition copy_int_array_safety_wit_2 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (IntArray.seg dest_pre 0 (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i l 0)) (nil)))) )
  **  (IntArray.undef_seg dest_pre (i + 1 ) n_pre )
  **  (IntArray.full src_pre n_pre l )
  **  ((( &( "dest" ) )) # Ptr  |-> dest_pre)
  **  ((( &( "src" ) )) # Ptr  |-> src_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition copy_int_array_entail_wit_1 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ”
  &&  (IntArray.undef_full dest_pre n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ”
  &&  (IntArray.seg dest_pre 0 0 (sublist (0) (0) (l)) )
  **  (IntArray.undef_seg dest_pre 0 n_pre )
  **  (IntArray.full src_pre n_pre l )
.

Definition copy_int_array_entail_wit_2 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (IntArray.seg dest_pre 0 (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i l 0)) (nil)))) )
  **  (IntArray.undef_seg dest_pre (i + 1 ) n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ”
  &&  (IntArray.seg dest_pre 0 (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (IntArray.undef_seg dest_pre (i + 1 ) n_pre )
  **  (IntArray.full src_pre n_pre l )
.

Definition copy_int_array_return_wit_1 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (IntArray.seg dest_pre 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg dest_pre i n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  (IntArray.full dest_pre n_pre l )
  **  (IntArray.full src_pre n_pre l )
.

Definition copy_int_array_partial_solve_wit_1 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (IntArray.seg dest_pre 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg dest_pre i n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (((src_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i src_pre i 0 n_pre l )
  **  (IntArray.seg dest_pre 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg dest_pre i n_pre )
.

Definition copy_int_array_partial_solve_wit_2 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (IntArray.full src_pre n_pre l )
  **  (IntArray.seg dest_pre 0 i (sublist (0) (i) (l)) )
  **  (IntArray.undef_seg dest_pre i n_pre )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (((dest_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg dest_pre (i + 1 ) n_pre )
  **  (IntArray.full src_pre n_pre l )
  **  (IntArray.seg dest_pre 0 i (sublist (0) (i) (l)) )
.

(*----- Function build_score_array -----*)

Definition build_score_array_safety_wit_1 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "src" ) )) # Ptr  |-> src_pre)
  **  ((( &( "dest" ) )) # Ptr  |-> dest_pre)
  **  (IntArray.undef_full dest_pre n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_score_array_safety_wit_2 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) (score_lv: (@list Z)) (retval: Z) ,
  “ (retval = (p145_signed_digit_score ((Znth i l 0)))) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.seg dest_pre 0 (i + 1 ) (app (score_lv) ((cons (retval) (nil)))) )
  **  (IntArray.undef_seg dest_pre (i + 1 ) n_pre )
  **  (IntArray.full src_pre n_pre l )
  **  ((( &( "dest" ) )) # Ptr  |-> dest_pre)
  **  ((( &( "src" ) )) # Ptr  |-> src_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition build_score_array_entail_wit_1 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN < (Znth (k_3) (l) (0))) /\ ((Znth (k_3) (l) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full dest_pre n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  EX (score_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.seg dest_pre 0 0 score_lv )
  **  (IntArray.undef_seg dest_pre 0 n_pre )
  **  (IntArray.full src_pre n_pre l )
.

Definition build_score_array_entail_wit_2 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) (score_lv_2: (@list Z)) (retval: Z) ,
  “ (retval = (p145_signed_digit_score ((Znth i l 0)))) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv_2)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv_2) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.seg dest_pre 0 (i + 1 ) (app (score_lv_2) ((cons (retval) (nil)))) )
  **  (IntArray.undef_seg dest_pre (i + 1 ) n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  EX (score_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.seg dest_pre 0 (i + 1 ) score_lv )
  **  (IntArray.undef_seg dest_pre (i + 1 ) n_pre )
  **  (IntArray.full src_pre n_pre l )
.

Definition build_score_array_return_wit_1 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) (score_lv_2: (@list Z)) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv_2)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((INT_MIN < (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((Znth (k_3) (score_lv_2) (0)) = (p145_signed_digit_score ((Znth (k_3) (l) (0)))))) ”
  &&  (IntArray.seg dest_pre 0 i score_lv_2 )
  **  (IntArray.undef_seg dest_pre i n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  EX (score_lv: (@list Z)) ,
  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (l) (0)))))) ”
  &&  (IntArray.full dest_pre n_pre score_lv )
  **  (IntArray.full src_pre n_pre l )
.

Definition build_score_array_partial_solve_wit_1 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) (score_lv: (@list Z)) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.seg dest_pre 0 i score_lv )
  **  (IntArray.undef_seg dest_pre i n_pre )
  **  (IntArray.full src_pre n_pre l )
|--
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (((src_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i src_pre i 0 n_pre l )
  **  (IntArray.seg dest_pre 0 i score_lv )
  **  (IntArray.undef_seg dest_pre i n_pre )
.

Definition build_score_array_partial_solve_wit_2_pure := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) (score_lv: (@list Z)) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.full src_pre n_pre l )
  **  ((( &( "dest" ) )) # Ptr  |-> dest_pre)
  **  ((( &( "src" ) )) # Ptr  |-> src_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.seg dest_pre 0 i score_lv )
  **  (IntArray.undef_seg dest_pre i n_pre )
|--
  “ ((Znth i l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i l 0)) ”
.

Definition build_score_array_partial_solve_wit_2_aux := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) (score_lv: (@list Z)) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.full src_pre n_pre l )
  **  (IntArray.seg dest_pre 0 i score_lv )
  **  (IntArray.undef_seg dest_pre i n_pre )
|--
  “ ((Znth i l 0) <= INT_MAX) ” 
  &&  “ (INT_MIN < (Znth i l 0)) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.full src_pre n_pre l )
  **  (IntArray.seg dest_pre 0 i score_lv )
  **  (IntArray.undef_seg dest_pre i n_pre )
.

Definition build_score_array_partial_solve_wit_2 := build_score_array_partial_solve_wit_2_pure -> build_score_array_partial_solve_wit_2_aux.

Definition build_score_array_partial_solve_wit_3 := 
forall (n_pre: Z) (src_pre: Z) (dest_pre: Z) (l: (@list Z)) (i: Z) (score_lv: (@list Z)) (retval: Z) ,
  “ (retval = (p145_signed_digit_score ((Znth i l 0)))) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (IntArray.full src_pre n_pre l )
  **  (IntArray.seg dest_pre 0 i score_lv )
  **  (IntArray.undef_seg dest_pre i n_pre )
|--
  “ (retval = (p145_signed_digit_score ((Znth i l 0)))) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (l) (0)))))) ”
  &&  (((dest_pre + (i * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg dest_pre (i + 1 ) n_pre )
  **  (IntArray.full src_pre n_pre l )
  **  (IntArray.seg dest_pre 0 i score_lv )
.

(*----- Function bubble_step -----*)

Definition bubble_step_safety_wit_1 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre score_lv )
|--
  “ ((j_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_pre - 1 )) ”
.

Definition bubble_step_safety_wit_2 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre score_lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_step_safety_wit_3 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre score_lv )
  **  ((( &( "m" ) )) # Int  |-> (Znth j_pre score_lv 0))
  **  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ ((j_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_pre - 1 )) ”
.

Definition bubble_step_safety_wit_4 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre score_lv )
  **  ((( &( "m" ) )) # Int  |-> (Znth j_pre score_lv 0))
  **  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_step_safety_wit_5 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre (replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j_pre score_lv 0))
  **  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ ((j_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_pre - 1 )) ”
.

Definition bubble_step_safety_wit_6 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre (replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j_pre score_lv 0))
  **  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_step_safety_wit_7 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j_pre data_lv 0))
  **  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
|--
  “ ((j_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_pre - 1 )) ”
.

Definition bubble_step_safety_wit_8 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j_pre data_lv 0))
  **  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_step_safety_wit_9 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth (j_pre) ((Znth (j_pre - 1 ) data_lv 0)) (data_lv)) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j_pre data_lv 0))
  **  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
|--
  “ ((j_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_pre - 1 )) ”
.

Definition bubble_step_safety_wit_10 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth (j_pre) ((Znth (j_pre - 1 ) data_lv 0)) (data_lv)) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j_pre data_lv 0))
  **  ((( &( "j" ) )) # Int  |-> j_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition bubble_step_return_wit_1 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre data_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) data_lv 0)) (data_lv)))) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
|--
  EX (score_lv1: (@list Z))  (data_lv1: (@list Z)) ,
  “ ((Zlength (data_lv1)) = n_pre) ” 
  &&  “ ((Zlength (score_lv1)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv1) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv1) (0)))))) ” 
  &&  “ (Permutation data_lv data_lv1 ) ”
  &&  (IntArray.full data_pre n_pre data_lv1 )
  **  (IntArray.full score_pre n_pre score_lv1 )
.

Definition bubble_step_return_wit_2 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) <= (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
|--
  EX (score_lv1: (@list Z))  (data_lv1: (@list Z)) ,
  “ ((Zlength (data_lv1)) = n_pre) ” 
  &&  “ ((Zlength (score_lv1)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv1) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv1) (0)))))) ” 
  &&  “ (Permutation data_lv data_lv1 ) ”
  &&  (IntArray.full data_pre n_pre data_lv1 )
  **  (IntArray.full score_pre n_pre score_lv1 )
.

Definition bubble_step_partial_solve_wit_1 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre score_lv )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((score_pre + ((j_pre - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j_pre - 1 ) score_lv 0))
  **  (IntArray.missing_i score_pre (j_pre - 1 ) 0 n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
.

Definition bubble_step_partial_solve_wit_2 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((score_pre + (j_pre * sizeof(INT) ) )) # Int  |-> (Znth j_pre score_lv 0))
  **  (IntArray.missing_i score_pre j_pre 0 n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
.

Definition bubble_step_partial_solve_wit_3 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((score_pre + (j_pre * sizeof(INT) ) )) # Int  |-> (Znth j_pre score_lv 0))
  **  (IntArray.missing_i score_pre j_pre 0 n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
.

Definition bubble_step_partial_solve_wit_4 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((score_pre + ((j_pre - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j_pre - 1 ) score_lv 0))
  **  (IntArray.missing_i score_pre (j_pre - 1 ) 0 n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
.

Definition bubble_step_partial_solve_wit_5 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((score_pre + (j_pre * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i score_pre j_pre 0 n_pre score_lv )
  **  (IntArray.full data_pre n_pre data_lv )
.

Definition bubble_step_partial_solve_wit_6 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre (replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)) )
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((score_pre + ((j_pre - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i score_pre (j_pre - 1 ) 0 n_pre (replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)) )
  **  (IntArray.full data_pre n_pre data_lv )
.

Definition bubble_step_partial_solve_wit_7 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
  **  (IntArray.full data_pre n_pre data_lv )
|--
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((data_pre + (j_pre * sizeof(INT) ) )) # Int  |-> (Znth j_pre data_lv 0))
  **  (IntArray.missing_i data_pre j_pre 0 n_pre data_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
.

Definition bubble_step_partial_solve_wit_8 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
|--
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((data_pre + ((j_pre - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j_pre - 1 ) data_lv 0))
  **  (IntArray.missing_i data_pre (j_pre - 1 ) 0 n_pre data_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
.

Definition bubble_step_partial_solve_wit_9 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
|--
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((data_pre + (j_pre * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data_pre j_pre 0 n_pre data_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
.

Definition bubble_step_partial_solve_wit_10 := 
forall (j_pre: Z) (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth (j_pre) ((Znth (j_pre - 1 ) data_lv 0)) (data_lv)) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
|--
  “ ((Znth (j_pre - 1 ) score_lv 0) > (Znth j_pre score_lv 0)) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ (1 <= j_pre) ” 
  &&  “ (j_pre < n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (data_lv) (0)))))) ”
  &&  (((data_pre + ((j_pre - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data_pre (j_pre - 1 ) 0 n_pre (replace_Znth (j_pre) ((Znth (j_pre - 1 ) data_lv 0)) (data_lv)) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j_pre - 1 )) ((Znth j_pre score_lv 0)) ((replace_Znth (j_pre) ((Znth (j_pre - 1 ) score_lv 0)) (score_lv)))) )
.

(*----- Function sort_by_points_arrays -----*)

Definition sort_by_points_arrays_safety_wit_1 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (data_lv) (0))) /\ ((Znth (k) (data_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (data_lv) (0)))))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre score_lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_by_points_arrays_safety_wit_2 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_by_points_arrays_safety_wit_3 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_by_points_arrays_safety_wit_4 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_by_points_arrays_safety_wit_5 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre cur_score_lv )
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_score_lv 0))
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_by_points_arrays_safety_wit_6 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre cur_score_lv )
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_score_lv 0))
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_by_points_arrays_safety_wit_7 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre (replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_score_lv 0))
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_by_points_arrays_safety_wit_8 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre (replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_score_lv 0))
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_by_points_arrays_safety_wit_9 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_lv 0))
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_by_points_arrays_safety_wit_10 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_lv 0))
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_by_points_arrays_safety_wit_11 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth (j) ((Znth (j - 1 ) cur_lv 0)) (cur_lv)) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_lv 0))
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_by_points_arrays_safety_wit_12 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth (j) ((Znth (j - 1 ) cur_lv 0)) (cur_lv)) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
  **  ((( &( "m" ) )) # Int  |-> (Znth j cur_lv 0))
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_by_points_arrays_safety_wit_13 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) <= (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre cur_score_lv )
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sort_by_points_arrays_safety_wit_14 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_lv 0)) (cur_lv)))) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
  **  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition sort_by_points_arrays_safety_wit_15 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ (j >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  ((( &( "data" ) )) # Ptr  |-> data_pre)
  **  ((( &( "score" ) )) # Ptr  |-> score_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_by_points_arrays_entail_wit_1 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (score_lv: (@list Z)) (data_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (data_lv)) = n_pre) ” 
  &&  “ ((Zlength (score_lv)) = n_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN < (Znth (k_3) (data_lv) (0))) /\ ((Znth (k_3) (data_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n_pre)) -> ((Znth (k_4) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_4) (data_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre data_lv )
  **  (IntArray.full score_pre n_pre score_lv )
|--
  EX (cur_score_lv: (@list Z))  (cur_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
.

Definition sort_by_points_arrays_entail_wit_2 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (i: Z) (cur_score_lv_2: (@list Z)) (cur_lv_2: (@list Z)) ,
  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv_2)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv_2)) = n_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN < (Znth (k_3) (cur_lv_2) (0))) /\ ((Znth (k_3) (cur_lv_2) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n_pre)) -> ((Znth (k_4) (cur_score_lv_2) (0)) = (p145_signed_digit_score ((Znth (k_4) (cur_lv_2) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv_2 )
  **  (IntArray.full score_pre n_pre cur_score_lv_2 )
|--
  EX (cur_score_lv: (@list Z))  (cur_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
.

Definition sort_by_points_arrays_entail_wit_3_1 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv_2: (@list Z)) (cur_lv_2: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv_2 0) > (Znth j cur_score_lv_2 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv_2)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv_2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv_2) (0))) /\ ((Znth (k) (cur_lv_2) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv_2) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv_2) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_lv_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_lv_2 0)) (cur_lv_2)))) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv_2 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv_2 0)) (cur_score_lv_2)))) )
|--
  EX (cur_score_lv: (@list Z))  (cur_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
.

Definition sort_by_points_arrays_entail_wit_3_2 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv_2: (@list Z)) (cur_lv_2: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv_2 0) <= (Znth j cur_score_lv_2 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv_2)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv_2)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv_2) (0))) /\ ((Znth (k) (cur_lv_2) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv_2) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv_2) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre cur_score_lv_2 )
  **  (IntArray.full data_pre n_pre cur_lv_2 )
|--
  EX (cur_score_lv: (@list Z))  (cur_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
.

Definition sort_by_points_arrays_entail_wit_4 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv_2: (@list Z)) (cur_lv_2: (@list Z)) ,
  “ (j >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv_2)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv_2)) = n_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((INT_MIN < (Znth (k_3) (cur_lv_2) (0))) /\ ((Znth (k_3) (cur_lv_2) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n_pre)) -> ((Znth (k_4) (cur_score_lv_2) (0)) = (p145_signed_digit_score ((Znth (k_4) (cur_lv_2) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv_2 )
  **  (IntArray.full score_pre n_pre cur_score_lv_2 )
|--
  EX (cur_score_lv: (@list Z))  (cur_lv: (@list Z)) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
.

Definition sort_by_points_arrays_return_wit_1 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (data_lv: (@list Z)) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ (i >= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((INT_MIN < (Znth (k_2) (cur_lv) (0))) /\ ((Znth (k_2) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_3) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
|--
  EX (out_score_lv: (@list Z))  (out_lv: (@list Z)) ,
  “ ((Zlength (out_lv)) = n_pre) ” 
  &&  “ ((Zlength (out_score_lv)) = n_pre) ” 
  &&  “ (p145_order_by_points_output_spec data_lv out_lv ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (out_score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (out_lv) (0)))))) ”
  &&  (IntArray.full data_pre n_pre out_lv )
  **  (IntArray.full score_pre n_pre out_score_lv )
.

Definition sort_by_points_arrays_partial_solve_wit_1 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre cur_score_lv )
|--
  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((score_pre + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_score_lv 0))
  **  (IntArray.missing_i score_pre (j - 1 ) 0 n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
.

Definition sort_by_points_arrays_partial_solve_wit_2 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((score_pre + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_score_lv 0))
  **  (IntArray.missing_i score_pre j 0 n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
.

Definition sort_by_points_arrays_partial_solve_wit_3 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((score_pre + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_score_lv 0))
  **  (IntArray.missing_i score_pre j 0 n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
.

Definition sort_by_points_arrays_partial_solve_wit_4 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((score_pre + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_score_lv 0))
  **  (IntArray.missing_i score_pre (j - 1 ) 0 n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
.

Definition sort_by_points_arrays_partial_solve_wit_5 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((score_pre + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i score_pre j 0 n_pre cur_score_lv )
  **  (IntArray.full data_pre n_pre cur_lv )
.

Definition sort_by_points_arrays_partial_solve_wit_6 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre (replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)) )
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((score_pre + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i score_pre (j - 1 ) 0 n_pre (replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)) )
  **  (IntArray.full data_pre n_pre cur_lv )
.

Definition sort_by_points_arrays_partial_solve_wit_7 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
  **  (IntArray.full data_pre n_pre cur_lv )
|--
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((data_pre + (j * sizeof(INT) ) )) # Int  |-> (Znth j cur_lv 0))
  **  (IntArray.missing_i data_pre j 0 n_pre cur_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
.

Definition sort_by_points_arrays_partial_solve_wit_8 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
|--
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((data_pre + ((j - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (j - 1 ) cur_lv 0))
  **  (IntArray.missing_i data_pre (j - 1 ) 0 n_pre cur_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
.

Definition sort_by_points_arrays_partial_solve_wit_9 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre cur_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
|--
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((data_pre + (j * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data_pre j 0 n_pre cur_lv )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
.

Definition sort_by_points_arrays_partial_solve_wit_10 := 
forall (n_pre: Z) (score_pre: Z) (data_pre: Z) (j: Z) (i: Z) (cur_score_lv: (@list Z)) (cur_lv: (@list Z)) ,
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (IntArray.full data_pre n_pre (replace_Znth (j) ((Znth (j - 1 ) cur_lv 0)) (cur_lv)) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
|--
  “ ((Znth (j - 1 ) cur_score_lv 0) > (Znth j cur_score_lv 0)) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (cur_lv)) = n_pre) ” 
  &&  “ ((Zlength (cur_score_lv)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((INT_MIN < (Znth (k) (cur_lv) (0))) /\ ((Znth (k) (cur_lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (cur_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (cur_lv) (0)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (1 <= j) ” 
  &&  “ (j <= n_pre) ”
  &&  (((data_pre + ((j - 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.missing_i data_pre (j - 1 ) 0 n_pre (replace_Znth (j) ((Znth (j - 1 ) cur_lv 0)) (cur_lv)) )
  **  (IntArray.full score_pre n_pre (replace_Znth ((j - 1 )) ((Znth j cur_score_lv 0)) ((replace_Znth (j) ((Znth (j - 1 ) cur_score_lv 0)) (cur_score_lv)))) )
.

(*----- Function p145_order_by_points -----*)

Definition p145_order_by_points_safety_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_2 := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_3 := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_4 := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ False ”
.

Definition p145_order_by_points_safety_wit_5 := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.full retval_2 nums_size_pre lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p145_order_by_points_safety_wit_6 := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 = 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.full retval_2 nums_size_pre lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
|--
  “ False ”
.

Definition p145_order_by_points_return_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (score_lv: (@list Z)) (out_score_lv: (@list Z)) (out_lv_2: (@list Z)) ,
  “ ((Zlength (out_lv_2)) = nums_size_pre) ” 
  &&  “ ((Zlength (out_score_lv)) = nums_size_pre) ” 
  &&  “ (p145_order_by_points_output_spec lv out_lv_2 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((Znth (k_2) (out_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (out_lv_2) (0)))))) ” 
  &&  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (lv) (0)))))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nums_size_pre)) -> ((INT_MIN < (Znth (k_3) (lv) (0))) /\ ((Znth (k_3) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_2 nums_size_pre out_lv_2 )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
|--
  (EX (retval_size: Z)  (retval_data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_data = 0) ” 
  &&  “ (retval_size = 0) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> retval_size)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full nums_pre nums_size_pre lv ))
  ||
  (EX (out_lv: (@list Z))  (out_data: Z) ,
  “ (retval <> 0) ” 
  &&  “ (out_data <> 0) ” 
  &&  “ ((Zlength (out_lv)) = nums_size_pre) ” 
  &&  “ (p145_order_by_points_output_spec lv out_lv ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> nums_size_pre)
  **  (IntArray.full out_data nums_size_pre out_lv )
  **  (IntArray.full nums_pre nums_size_pre lv ))
.

Definition p145_order_by_points_partial_solve_wit_1 := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) ,
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full nums_pre nums_size_pre lv )
.

Definition p145_order_by_points_partial_solve_wit_2_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_2_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full nums_pre nums_size_pre lv )
.

Definition p145_order_by_points_partial_solve_wit_2 := p145_order_by_points_partial_solve_wit_2_pure -> p145_order_by_points_partial_solve_wit_2_aux.

Definition p145_order_by_points_partial_solve_wit_3_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
  **  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_3_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_2 nums_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.full nums_pre nums_size_pre lv )
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_2 nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p145_order_by_points_partial_solve_wit_3 := p145_order_by_points_partial_solve_wit_3_pure -> p145_order_by_points_partial_solve_wit_3_aux.

Definition p145_order_by_points_partial_solve_wit_4_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_2 nums_size_pre lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ”
.

Definition p145_order_by_points_partial_solve_wit_4_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_2 nums_size_pre lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_2 nums_size_pre lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p145_order_by_points_partial_solve_wit_4 := p145_order_by_points_partial_solve_wit_4_pure -> p145_order_by_points_partial_solve_wit_4_aux.

Definition p145_order_by_points_partial_solve_wit_5_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((INT_MIN < (Znth (k_2) (lv) (0))) /\ ((Znth (k_2) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.full retval_2 nums_size_pre lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ”
.

Definition p145_order_by_points_partial_solve_wit_5_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((INT_MIN < (Znth (k_2) (lv) (0))) /\ ((Znth (k_2) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.full retval_2 nums_size_pre lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((INT_MIN < (Znth (k_2) (lv) (0))) /\ ((Znth (k_2) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.undef_full retval_3 nums_size_pre )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  (IntArray.full retval_2 nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p145_order_by_points_partial_solve_wit_5 := p145_order_by_points_partial_solve_wit_5_pure -> p145_order_by_points_partial_solve_wit_5_aux.

Definition p145_order_by_points_partial_solve_wit_6_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (score_lv: (@list Z)) ,
  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nums_size_pre)) -> ((Znth (k_3) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_3) (lv) (0)))))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nums_size_pre)) -> ((INT_MIN < (Znth (k_4) (lv) (0))) /\ ((Znth (k_4) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_3 nums_size_pre score_lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  (IntArray.full retval_2 nums_size_pre lv )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (lv) (0)))))) ”
.

Definition p145_order_by_points_partial_solve_wit_6_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (score_lv: (@list Z)) ,
  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nums_size_pre)) -> ((Znth (k_3) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_3) (lv) (0)))))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nums_size_pre)) -> ((INT_MIN < (Znth (k_4) (lv) (0))) /\ ((Znth (k_4) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_3 nums_size_pre score_lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  (IntArray.full retval_2 nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((INT_MIN < (Znth (k) (lv) (0))) /\ ((Znth (k) (lv) (0)) <= INT_MAX))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((Znth (k_2) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (lv) (0)))))) ” 
  &&  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nums_size_pre)) -> ((Znth (k_3) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k_3) (lv) (0)))))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nums_size_pre)) -> ((INT_MIN < (Znth (k_4) (lv) (0))) /\ ((Znth (k_4) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_2 nums_size_pre lv )
  **  (IntArray.full retval_3 nums_size_pre score_lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p145_order_by_points_partial_solve_wit_6 := p145_order_by_points_partial_solve_wit_6_pure -> p145_order_by_points_partial_solve_wit_6_aux.

Definition p145_order_by_points_partial_solve_wit_7_pure := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (score_lv: (@list Z)) (out_score_lv: (@list Z)) (out_lv: (@list Z)) ,
  “ ((Zlength (out_lv)) = nums_size_pre) ” 
  &&  “ ((Zlength (out_score_lv)) = nums_size_pre) ” 
  &&  “ (p145_order_by_points_output_spec lv out_lv ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((Znth (k_2) (out_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (out_lv) (0)))))) ” 
  &&  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (lv) (0)))))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nums_size_pre)) -> ((INT_MIN < (Znth (k_3) (lv) (0))) /\ ((Znth (k_3) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_2 nums_size_pre out_lv )
  **  (IntArray.full retval_3 nums_size_pre out_score_lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "score" ) )) # Ptr  |-> retval_3)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "nums_size" ) )) # Int  |-> nums_size_pre)
  **  ((( &( "nums" ) )) # Ptr  |-> nums_pre)
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ ((Zlength (out_score_lv)) = nums_size_pre) ”
.

Definition p145_order_by_points_partial_solve_wit_7_aux := 
forall (nums_size_pre: Z) (nums_pre: Z) (lv: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) (score_lv: (@list Z)) (out_score_lv: (@list Z)) (out_lv: (@list Z)) ,
  “ ((Zlength (out_lv)) = nums_size_pre) ” 
  &&  “ ((Zlength (out_score_lv)) = nums_size_pre) ” 
  &&  “ (p145_order_by_points_output_spec lv out_lv ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((Znth (k_2) (out_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (out_lv) (0)))))) ” 
  &&  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (lv) (0)))))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nums_size_pre)) -> ((INT_MIN < (Znth (k_3) (lv) (0))) /\ ((Znth (k_3) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_2 nums_size_pre out_lv )
  **  (IntArray.full retval_3 nums_size_pre out_score_lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  “ (0 <= nums_size_pre) ” 
  &&  “ ((Zlength (out_score_lv)) = nums_size_pre) ” 
  &&  “ ((Zlength (out_lv)) = nums_size_pre) ” 
  &&  “ ((Zlength (out_score_lv)) = nums_size_pre) ” 
  &&  “ (p145_order_by_points_output_spec lv out_lv ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nums_size_pre)) -> ((Znth (k_2) (out_score_lv) (0)) = (p145_signed_digit_score ((Znth (k_2) (out_lv) (0)))))) ” 
  &&  “ ((Zlength (score_lv)) = nums_size_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nums_size_pre)) -> ((Znth (k) (score_lv) (0)) = (p145_signed_digit_score ((Znth (k) (lv) (0)))))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= nums_size_pre) ” 
  &&  “ (nums_size_pre < INT_MAX) ” 
  &&  “ ((Zlength (lv)) = nums_size_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nums_size_pre)) -> ((INT_MIN < (Znth (k_3) (lv) (0))) /\ ((Znth (k_3) (lv) (0)) <= INT_MAX))) ”
  &&  (IntArray.full retval_3 nums_size_pre out_score_lv )
  **  (IntArray.full retval_2 nums_size_pre out_lv )
  **  (IntArray.full nums_pre nums_size_pre lv )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
.

Definition p145_order_by_points_partial_solve_wit_7 := p145_order_by_points_partial_solve_wit_7_pure -> p145_order_by_points_partial_solve_wit_7_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_copy_int_array_safety_wit_1 : copy_int_array_safety_wit_1.
Axiom proof_of_copy_int_array_safety_wit_2 : copy_int_array_safety_wit_2.
Axiom proof_of_copy_int_array_entail_wit_1 : copy_int_array_entail_wit_1.
Axiom proof_of_copy_int_array_entail_wit_2 : copy_int_array_entail_wit_2.
Axiom proof_of_copy_int_array_return_wit_1 : copy_int_array_return_wit_1.
Axiom proof_of_copy_int_array_partial_solve_wit_1 : copy_int_array_partial_solve_wit_1.
Axiom proof_of_copy_int_array_partial_solve_wit_2 : copy_int_array_partial_solve_wit_2.
Axiom proof_of_build_score_array_safety_wit_1 : build_score_array_safety_wit_1.
Axiom proof_of_build_score_array_safety_wit_2 : build_score_array_safety_wit_2.
Axiom proof_of_build_score_array_entail_wit_1 : build_score_array_entail_wit_1.
Axiom proof_of_build_score_array_entail_wit_2 : build_score_array_entail_wit_2.
Axiom proof_of_build_score_array_return_wit_1 : build_score_array_return_wit_1.
Axiom proof_of_build_score_array_partial_solve_wit_1 : build_score_array_partial_solve_wit_1.
Axiom proof_of_build_score_array_partial_solve_wit_2_pure : build_score_array_partial_solve_wit_2_pure.
Axiom proof_of_build_score_array_partial_solve_wit_2 : build_score_array_partial_solve_wit_2.
Axiom proof_of_build_score_array_partial_solve_wit_3 : build_score_array_partial_solve_wit_3.
Axiom proof_of_bubble_step_safety_wit_1 : bubble_step_safety_wit_1.
Axiom proof_of_bubble_step_safety_wit_2 : bubble_step_safety_wit_2.
Axiom proof_of_bubble_step_safety_wit_3 : bubble_step_safety_wit_3.
Axiom proof_of_bubble_step_safety_wit_4 : bubble_step_safety_wit_4.
Axiom proof_of_bubble_step_safety_wit_5 : bubble_step_safety_wit_5.
Axiom proof_of_bubble_step_safety_wit_6 : bubble_step_safety_wit_6.
Axiom proof_of_bubble_step_safety_wit_7 : bubble_step_safety_wit_7.
Axiom proof_of_bubble_step_safety_wit_8 : bubble_step_safety_wit_8.
Axiom proof_of_bubble_step_safety_wit_9 : bubble_step_safety_wit_9.
Axiom proof_of_bubble_step_safety_wit_10 : bubble_step_safety_wit_10.
Axiom proof_of_bubble_step_return_wit_1 : bubble_step_return_wit_1.
Axiom proof_of_bubble_step_return_wit_2 : bubble_step_return_wit_2.
Axiom proof_of_bubble_step_partial_solve_wit_1 : bubble_step_partial_solve_wit_1.
Axiom proof_of_bubble_step_partial_solve_wit_2 : bubble_step_partial_solve_wit_2.
Axiom proof_of_bubble_step_partial_solve_wit_3 : bubble_step_partial_solve_wit_3.
Axiom proof_of_bubble_step_partial_solve_wit_4 : bubble_step_partial_solve_wit_4.
Axiom proof_of_bubble_step_partial_solve_wit_5 : bubble_step_partial_solve_wit_5.
Axiom proof_of_bubble_step_partial_solve_wit_6 : bubble_step_partial_solve_wit_6.
Axiom proof_of_bubble_step_partial_solve_wit_7 : bubble_step_partial_solve_wit_7.
Axiom proof_of_bubble_step_partial_solve_wit_8 : bubble_step_partial_solve_wit_8.
Axiom proof_of_bubble_step_partial_solve_wit_9 : bubble_step_partial_solve_wit_9.
Axiom proof_of_bubble_step_partial_solve_wit_10 : bubble_step_partial_solve_wit_10.
Axiom proof_of_sort_by_points_arrays_safety_wit_1 : sort_by_points_arrays_safety_wit_1.
Axiom proof_of_sort_by_points_arrays_safety_wit_2 : sort_by_points_arrays_safety_wit_2.
Axiom proof_of_sort_by_points_arrays_safety_wit_3 : sort_by_points_arrays_safety_wit_3.
Axiom proof_of_sort_by_points_arrays_safety_wit_4 : sort_by_points_arrays_safety_wit_4.
Axiom proof_of_sort_by_points_arrays_safety_wit_5 : sort_by_points_arrays_safety_wit_5.
Axiom proof_of_sort_by_points_arrays_safety_wit_6 : sort_by_points_arrays_safety_wit_6.
Axiom proof_of_sort_by_points_arrays_safety_wit_7 : sort_by_points_arrays_safety_wit_7.
Axiom proof_of_sort_by_points_arrays_safety_wit_8 : sort_by_points_arrays_safety_wit_8.
Axiom proof_of_sort_by_points_arrays_safety_wit_9 : sort_by_points_arrays_safety_wit_9.
Axiom proof_of_sort_by_points_arrays_safety_wit_10 : sort_by_points_arrays_safety_wit_10.
Axiom proof_of_sort_by_points_arrays_safety_wit_11 : sort_by_points_arrays_safety_wit_11.
Axiom proof_of_sort_by_points_arrays_safety_wit_12 : sort_by_points_arrays_safety_wit_12.
Axiom proof_of_sort_by_points_arrays_safety_wit_13 : sort_by_points_arrays_safety_wit_13.
Axiom proof_of_sort_by_points_arrays_safety_wit_14 : sort_by_points_arrays_safety_wit_14.
Axiom proof_of_sort_by_points_arrays_safety_wit_15 : sort_by_points_arrays_safety_wit_15.
Axiom proof_of_sort_by_points_arrays_entail_wit_1 : sort_by_points_arrays_entail_wit_1.
Axiom proof_of_sort_by_points_arrays_entail_wit_2 : sort_by_points_arrays_entail_wit_2.
Axiom proof_of_sort_by_points_arrays_entail_wit_3_1 : sort_by_points_arrays_entail_wit_3_1.
Axiom proof_of_sort_by_points_arrays_entail_wit_3_2 : sort_by_points_arrays_entail_wit_3_2.
Axiom proof_of_sort_by_points_arrays_entail_wit_4 : sort_by_points_arrays_entail_wit_4.
Axiom proof_of_sort_by_points_arrays_return_wit_1 : sort_by_points_arrays_return_wit_1.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_1 : sort_by_points_arrays_partial_solve_wit_1.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_2 : sort_by_points_arrays_partial_solve_wit_2.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_3 : sort_by_points_arrays_partial_solve_wit_3.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_4 : sort_by_points_arrays_partial_solve_wit_4.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_5 : sort_by_points_arrays_partial_solve_wit_5.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_6 : sort_by_points_arrays_partial_solve_wit_6.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_7 : sort_by_points_arrays_partial_solve_wit_7.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_8 : sort_by_points_arrays_partial_solve_wit_8.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_9 : sort_by_points_arrays_partial_solve_wit_9.
Axiom proof_of_sort_by_points_arrays_partial_solve_wit_10 : sort_by_points_arrays_partial_solve_wit_10.
Axiom proof_of_p145_order_by_points_safety_wit_1 : p145_order_by_points_safety_wit_1.
Axiom proof_of_p145_order_by_points_safety_wit_2 : p145_order_by_points_safety_wit_2.
Axiom proof_of_p145_order_by_points_safety_wit_3 : p145_order_by_points_safety_wit_3.
Axiom proof_of_p145_order_by_points_safety_wit_4 : p145_order_by_points_safety_wit_4.
Axiom proof_of_p145_order_by_points_safety_wit_5 : p145_order_by_points_safety_wit_5.
Axiom proof_of_p145_order_by_points_safety_wit_6 : p145_order_by_points_safety_wit_6.
Axiom proof_of_p145_order_by_points_return_wit_1 : p145_order_by_points_return_wit_1.
Axiom proof_of_p145_order_by_points_partial_solve_wit_1 : p145_order_by_points_partial_solve_wit_1.
Axiom proof_of_p145_order_by_points_partial_solve_wit_2_pure : p145_order_by_points_partial_solve_wit_2_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_2 : p145_order_by_points_partial_solve_wit_2.
Axiom proof_of_p145_order_by_points_partial_solve_wit_3_pure : p145_order_by_points_partial_solve_wit_3_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_3 : p145_order_by_points_partial_solve_wit_3.
Axiom proof_of_p145_order_by_points_partial_solve_wit_4_pure : p145_order_by_points_partial_solve_wit_4_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_4 : p145_order_by_points_partial_solve_wit_4.
Axiom proof_of_p145_order_by_points_partial_solve_wit_5_pure : p145_order_by_points_partial_solve_wit_5_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_5 : p145_order_by_points_partial_solve_wit_5.
Axiom proof_of_p145_order_by_points_partial_solve_wit_6_pure : p145_order_by_points_partial_solve_wit_6_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_6 : p145_order_by_points_partial_solve_wit_6.
Axiom proof_of_p145_order_by_points_partial_solve_wit_7_pure : p145_order_by_points_partial_solve_wit_7_pure.
Axiom proof_of_p145_order_by_points_partial_solve_wit_7 : p145_order_by_points_partial_solve_wit_7.

End VC_Correct.
