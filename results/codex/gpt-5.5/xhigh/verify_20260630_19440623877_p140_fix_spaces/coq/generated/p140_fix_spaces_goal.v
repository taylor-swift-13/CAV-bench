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
Require Import string_bridge.
Require Import p140_fix_spaces.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p140_fix_spaces -----*)

Definition p140_fix_spaces_safety_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "spacelen" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ ((spacelen_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_11 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_12 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_17 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_18 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (((k_v + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k_v + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_19 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_20 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_21 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_22 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_23 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_24 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v <= 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_25 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_26 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> ((k_v + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_27 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_28 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v <= 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_29 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v <= 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_30 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (((k_v + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k_v + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_31 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_32 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= ((k_v + 1 ) + 1 )) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (((k_v + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v (((k_v + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> ((k_v + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((((k_v + 1 ) + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((k_v + 1 ) + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_33 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= ((k_v + 1 ) + 1 )) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (((k_v + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v (((k_v + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> ((k_v + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_34 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (((k_v + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k_v + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_35 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_36 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> ((k_v + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((i_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_37 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= ((k_v + 1 ) + 1 )) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (((k_v + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v (((k_v + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (((k_v + 1 ) + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((i_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_38 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> ((k_v + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((i_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_39 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v <= 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> i_v)
|--
  “ ((i_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_40 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen_v + 1 ))
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ ((i_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_41 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_42 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v = 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_43 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_44 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_45 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_46 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_47 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_48 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_49 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_50 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((k_v + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k_v + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_51 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_52 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_53 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_54 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_55 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_56 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (text_v: Z) (n_v: Z) (out_v: Z) (k_v: Z) (spacelen_v: Z) (i_v: Z) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= len) ” 
  &&  “ (out_l = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_v)
  **  ((( &( "i" ) )) # Int  |-> i_v)
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_entail_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_pre = text_pre) ” 
  &&  “ (retval = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (Zlength (out_l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + 0 ) <= 0) ” 
  &&  “ (out_l = (fix_spaces_prefix (0) (l))) ” 
  &&  “ (0 = (fix_spaces_pending (0) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < 0)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval_2 0 out_l )
  **  (CharArray.undef_seg retval_2 0 (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l_2 )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ ((i_v + 1 ) <= n_v) ” 
  &&  “ (0 <= (spacelen_v + 1 )) ” 
  &&  “ ((spacelen_v + 1 ) <= (i_v + 1 )) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= (i_v + 1 )) ” 
  &&  “ ((k_v + (spacelen_v + 1 ) ) <= (i_v + 1 )) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i_v + 1 )) (l))) ” 
  &&  “ ((spacelen_v + 1 ) = (fix_spaces_pending ((i_v + 1 )) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v <= 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ ((i_v + 1 ) <= n_v) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ ((k_v + 1 ) = (Zlength (out_l))) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ ((k_v + 1 ) <= (i_v + 1 )) ” 
  &&  “ (((k_v + 1 ) + 0 ) <= (i_v + 1 )) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i_v + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i_v + 1 )) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (k_v + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v (k_v + 1 ) out_l )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l_2) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ ((i_v + 1 ) <= n_v) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ (((k_v + 1 ) + 1 ) = (Zlength (out_l))) ” 
  &&  “ (0 <= ((k_v + 1 ) + 1 )) ” 
  &&  “ (((k_v + 1 ) + 1 ) <= (i_v + 1 )) ” 
  &&  “ ((((k_v + 1 ) + 1 ) + 0 ) <= (i_v + 1 )) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i_v + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i_v + 1 )) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < ((k_v + 1 ) + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v ((k_v + 1 ) + 1 ) out_l )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= ((k_v + 1 ) + 1 )) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out_v (((k_v + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l_2) ((cons (95) (nil))))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v (((k_v + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ ((i_v + 1 ) <= n_v) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ ((((k_v + 1 ) + 1 ) + 1 ) = (Zlength (out_l))) ” 
  &&  “ (0 <= (((k_v + 1 ) + 1 ) + 1 )) ” 
  &&  “ ((((k_v + 1 ) + 1 ) + 1 ) <= (i_v + 1 )) ” 
  &&  “ (((((k_v + 1 ) + 1 ) + 1 ) + 0 ) <= (i_v + 1 )) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i_v + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i_v + 1 )) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (((k_v + 1 ) + 1 ) + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v (((k_v + 1 ) + 1 ) + 1 ) out_l )
  **  (CharArray.undef_seg out_v (((k_v + 1 ) + 1 ) + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l_2) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i_v (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ ((i_v + 1 ) <= n_v) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i_v + 1 )) ” 
  &&  “ (((k_v + 1 ) + 1 ) = (Zlength (out_l))) ” 
  &&  “ (0 <= ((k_v + 1 ) + 1 )) ” 
  &&  “ (((k_v + 1 ) + 1 ) <= (i_v + 1 )) ” 
  &&  “ ((((k_v + 1 ) + 1 ) + 0 ) <= (i_v + 1 )) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i_v + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i_v + 1 )) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < ((k_v + 1 ) + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v ((k_v + 1 ) + 1 ) out_l )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_3_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < len)) -> ((Znth (j_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < k_v)) -> ((Znth (j_4) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l_2) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ ((k_v + 1 ) = (Zlength (out_l))) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ ((k_v + 1 ) <= len) ” 
  &&  “ (out_l = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (k_v + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v (k_v + 1 ) out_l )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_3_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < len)) -> ((Znth (j_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < k_v)) -> ((Znth (j_4) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l_2) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (((k_v + 1 ) + 1 ) = (Zlength (out_l))) ” 
  &&  “ (0 <= ((k_v + 1 ) + 1 )) ” 
  &&  “ (((k_v + 1 ) + 1 ) <= len) ” 
  &&  “ (out_l = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < ((k_v + 1 ) + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v ((k_v + 1 ) + 1 ) out_l )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_3_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < len)) -> ((Znth (j_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < k_v)) -> ((Znth (j_4) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l_2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ ((k_v + 1 ) = (Zlength (out_l))) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ ((k_v + 1 ) <= len) ” 
  &&  “ (out_l = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (k_v + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v (k_v + 1 ) out_l )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_3_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l_2: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v <= 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < len)) -> ((Znth (j_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < k_v)) -> ((Znth (j_4) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l_2 )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= len) ” 
  &&  “ (out_l = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (text_v: Z) (n_v: Z) (out_v: Z) (k_v: Z) (i_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < len)) -> ((Znth (j_3) (l) (0)) <> 0)) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= len) ” 
  &&  “ (out_l_2 = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l_2 ) ” 
  &&  “ forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < k_v)) -> ((Znth (j_4) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= len) ” 
  &&  “ (out_l = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_return_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (text_v: Z) (n_v: Z) (out_v: Z) (k_v: Z) (i_v: Z) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (k_v = (Zlength (out_l_2))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= len) ” 
  &&  “ (out_l_2 = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l_2 ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v (k_v + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v (out_len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out_v (out_len + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_1_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p140_fix_spaces_partial_solve_wit_1_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_1 := p140_fix_spaces_partial_solve_wit_1_pure -> p140_fix_spaces_partial_solve_wit_1_aux.

Definition p140_fix_spaces_partial_solve_wit_2_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p140_fix_spaces_partial_solve_wit_2_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_2 := p140_fix_spaces_partial_solve_wit_2_pure -> p140_fix_spaces_partial_solve_wit_2_aux.

Definition p140_fix_spaces_partial_solve_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((text_v + (i_v * sizeof(CHAR) ) )) # Char  |-> (Znth i_v (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i text_v i_v 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
.

Definition p140_fix_spaces_partial_solve_wit_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
.

Definition p140_fix_spaces_partial_solve_wit_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + ((k_v + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v (k_v + 1 ) (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
.

Definition p140_fix_spaces_partial_solve_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + ((k_v + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v (k_v + 1 ) (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= ((k_v + 1 ) + 1 )) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (((k_v + 1 ) + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v ((k_v + 1 ) + 1 ) ((k_v + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full out_v ((k_v + 1 ) + 1 ) (app ((app (out_l) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + ((k_v + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v (k_v + 1 ) (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_11 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v <= 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v <= 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ ((Znth i_v (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i_v < n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
.

Definition p140_fix_spaces_partial_solve_wit_12 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v = 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
.

Definition p140_fix_spaces_partial_solve_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
.

Definition p140_fix_spaces_partial_solve_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v = 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + ((k_v + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v (k_v + 1 ) (k_v + 1 ) (len + 1 ) )
  **  (CharArray.full out_v (k_v + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_v: Z) (out_l: (@list Z)) (k_v: Z) (spacelen_v: Z) (i_v: Z) (n_v: Z) (text_v: Z) ,
  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen_v > 2) ” 
  &&  “ (spacelen_v <> 2) ” 
  &&  “ (spacelen_v <> 1) ” 
  &&  “ (i_v >= n_v) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i_v) ” 
  &&  “ (i_v <= n_v) ” 
  &&  “ (0 <= spacelen_v) ” 
  &&  “ (spacelen_v <= i_v) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= i_v) ” 
  &&  “ ((k_v + spacelen_v ) <= i_v) ” 
  &&  “ (out_l = (fix_spaces_prefix (i_v) (l))) ” 
  &&  “ (spacelen_v = (fix_spaces_pending (i_v) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
.

Definition p140_fix_spaces_partial_solve_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (text_v: Z) (n_v: Z) (out_v: Z) (k_v: Z) (i_v: Z) ,
  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= len) ” 
  &&  “ (out_l = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (text_v = text_pre) ” 
  &&  “ (n_v = len) ” 
  &&  “ (i_v = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (k_v = (Zlength (out_l))) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= len) ” 
  &&  “ (out_l = (fix_spaces_output (l))) ” 
  &&  “ (problem_140_spec l out_l ) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_v)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v (len + 1 ) )
  **  (CharArray.full text_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_v k_v out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p140_fix_spaces_safety_wit_1 : p140_fix_spaces_safety_wit_1.
Axiom proof_of_p140_fix_spaces_safety_wit_2 : p140_fix_spaces_safety_wit_2.
Axiom proof_of_p140_fix_spaces_safety_wit_3 : p140_fix_spaces_safety_wit_3.
Axiom proof_of_p140_fix_spaces_safety_wit_4 : p140_fix_spaces_safety_wit_4.
Axiom proof_of_p140_fix_spaces_safety_wit_5 : p140_fix_spaces_safety_wit_5.
Axiom proof_of_p140_fix_spaces_safety_wit_6 : p140_fix_spaces_safety_wit_6.
Axiom proof_of_p140_fix_spaces_safety_wit_7 : p140_fix_spaces_safety_wit_7.
Axiom proof_of_p140_fix_spaces_safety_wit_8 : p140_fix_spaces_safety_wit_8.
Axiom proof_of_p140_fix_spaces_safety_wit_9 : p140_fix_spaces_safety_wit_9.
Axiom proof_of_p140_fix_spaces_safety_wit_10 : p140_fix_spaces_safety_wit_10.
Axiom proof_of_p140_fix_spaces_safety_wit_11 : p140_fix_spaces_safety_wit_11.
Axiom proof_of_p140_fix_spaces_safety_wit_12 : p140_fix_spaces_safety_wit_12.
Axiom proof_of_p140_fix_spaces_safety_wit_13 : p140_fix_spaces_safety_wit_13.
Axiom proof_of_p140_fix_spaces_safety_wit_14 : p140_fix_spaces_safety_wit_14.
Axiom proof_of_p140_fix_spaces_safety_wit_15 : p140_fix_spaces_safety_wit_15.
Axiom proof_of_p140_fix_spaces_safety_wit_16 : p140_fix_spaces_safety_wit_16.
Axiom proof_of_p140_fix_spaces_safety_wit_17 : p140_fix_spaces_safety_wit_17.
Axiom proof_of_p140_fix_spaces_safety_wit_18 : p140_fix_spaces_safety_wit_18.
Axiom proof_of_p140_fix_spaces_safety_wit_19 : p140_fix_spaces_safety_wit_19.
Axiom proof_of_p140_fix_spaces_safety_wit_20 : p140_fix_spaces_safety_wit_20.
Axiom proof_of_p140_fix_spaces_safety_wit_21 : p140_fix_spaces_safety_wit_21.
Axiom proof_of_p140_fix_spaces_safety_wit_22 : p140_fix_spaces_safety_wit_22.
Axiom proof_of_p140_fix_spaces_safety_wit_23 : p140_fix_spaces_safety_wit_23.
Axiom proof_of_p140_fix_spaces_safety_wit_24 : p140_fix_spaces_safety_wit_24.
Axiom proof_of_p140_fix_spaces_safety_wit_25 : p140_fix_spaces_safety_wit_25.
Axiom proof_of_p140_fix_spaces_safety_wit_26 : p140_fix_spaces_safety_wit_26.
Axiom proof_of_p140_fix_spaces_safety_wit_27 : p140_fix_spaces_safety_wit_27.
Axiom proof_of_p140_fix_spaces_safety_wit_28 : p140_fix_spaces_safety_wit_28.
Axiom proof_of_p140_fix_spaces_safety_wit_29 : p140_fix_spaces_safety_wit_29.
Axiom proof_of_p140_fix_spaces_safety_wit_30 : p140_fix_spaces_safety_wit_30.
Axiom proof_of_p140_fix_spaces_safety_wit_31 : p140_fix_spaces_safety_wit_31.
Axiom proof_of_p140_fix_spaces_safety_wit_32 : p140_fix_spaces_safety_wit_32.
Axiom proof_of_p140_fix_spaces_safety_wit_33 : p140_fix_spaces_safety_wit_33.
Axiom proof_of_p140_fix_spaces_safety_wit_34 : p140_fix_spaces_safety_wit_34.
Axiom proof_of_p140_fix_spaces_safety_wit_35 : p140_fix_spaces_safety_wit_35.
Axiom proof_of_p140_fix_spaces_safety_wit_36 : p140_fix_spaces_safety_wit_36.
Axiom proof_of_p140_fix_spaces_safety_wit_37 : p140_fix_spaces_safety_wit_37.
Axiom proof_of_p140_fix_spaces_safety_wit_38 : p140_fix_spaces_safety_wit_38.
Axiom proof_of_p140_fix_spaces_safety_wit_39 : p140_fix_spaces_safety_wit_39.
Axiom proof_of_p140_fix_spaces_safety_wit_40 : p140_fix_spaces_safety_wit_40.
Axiom proof_of_p140_fix_spaces_safety_wit_41 : p140_fix_spaces_safety_wit_41.
Axiom proof_of_p140_fix_spaces_safety_wit_42 : p140_fix_spaces_safety_wit_42.
Axiom proof_of_p140_fix_spaces_safety_wit_43 : p140_fix_spaces_safety_wit_43.
Axiom proof_of_p140_fix_spaces_safety_wit_44 : p140_fix_spaces_safety_wit_44.
Axiom proof_of_p140_fix_spaces_safety_wit_45 : p140_fix_spaces_safety_wit_45.
Axiom proof_of_p140_fix_spaces_safety_wit_46 : p140_fix_spaces_safety_wit_46.
Axiom proof_of_p140_fix_spaces_safety_wit_47 : p140_fix_spaces_safety_wit_47.
Axiom proof_of_p140_fix_spaces_safety_wit_48 : p140_fix_spaces_safety_wit_48.
Axiom proof_of_p140_fix_spaces_safety_wit_49 : p140_fix_spaces_safety_wit_49.
Axiom proof_of_p140_fix_spaces_safety_wit_50 : p140_fix_spaces_safety_wit_50.
Axiom proof_of_p140_fix_spaces_safety_wit_51 : p140_fix_spaces_safety_wit_51.
Axiom proof_of_p140_fix_spaces_safety_wit_52 : p140_fix_spaces_safety_wit_52.
Axiom proof_of_p140_fix_spaces_safety_wit_53 : p140_fix_spaces_safety_wit_53.
Axiom proof_of_p140_fix_spaces_safety_wit_54 : p140_fix_spaces_safety_wit_54.
Axiom proof_of_p140_fix_spaces_safety_wit_55 : p140_fix_spaces_safety_wit_55.
Axiom proof_of_p140_fix_spaces_safety_wit_56 : p140_fix_spaces_safety_wit_56.
Axiom proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2_1 : p140_fix_spaces_entail_wit_2_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2_2 : p140_fix_spaces_entail_wit_2_2.
Axiom proof_of_p140_fix_spaces_entail_wit_2_3 : p140_fix_spaces_entail_wit_2_3.
Axiom proof_of_p140_fix_spaces_entail_wit_2_4 : p140_fix_spaces_entail_wit_2_4.
Axiom proof_of_p140_fix_spaces_entail_wit_2_5 : p140_fix_spaces_entail_wit_2_5.
Axiom proof_of_p140_fix_spaces_entail_wit_3_1 : p140_fix_spaces_entail_wit_3_1.
Axiom proof_of_p140_fix_spaces_entail_wit_3_2 : p140_fix_spaces_entail_wit_3_2.
Axiom proof_of_p140_fix_spaces_entail_wit_3_3 : p140_fix_spaces_entail_wit_3_3.
Axiom proof_of_p140_fix_spaces_entail_wit_3_4 : p140_fix_spaces_entail_wit_3_4.
Axiom proof_of_p140_fix_spaces_entail_wit_4 : p140_fix_spaces_entail_wit_4.
Axiom proof_of_p140_fix_spaces_return_wit_1 : p140_fix_spaces_return_wit_1.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_1_pure : p140_fix_spaces_partial_solve_wit_1_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_1 : p140_fix_spaces_partial_solve_wit_1.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_2_pure : p140_fix_spaces_partial_solve_wit_2_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_2 : p140_fix_spaces_partial_solve_wit_2.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_3 : p140_fix_spaces_partial_solve_wit_3.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_4 : p140_fix_spaces_partial_solve_wit_4.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_5 : p140_fix_spaces_partial_solve_wit_5.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_6 : p140_fix_spaces_partial_solve_wit_6.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_7 : p140_fix_spaces_partial_solve_wit_7.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_8 : p140_fix_spaces_partial_solve_wit_8.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_9 : p140_fix_spaces_partial_solve_wit_9.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_10 : p140_fix_spaces_partial_solve_wit_10.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_11 : p140_fix_spaces_partial_solve_wit_11.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_12 : p140_fix_spaces_partial_solve_wit_12.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_13 : p140_fix_spaces_partial_solve_wit_13.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_14 : p140_fix_spaces_partial_solve_wit_14.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_15 : p140_fix_spaces_partial_solve_wit_15.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_16 : p140_fix_spaces_partial_solve_wit_16.

End VC_Correct.
