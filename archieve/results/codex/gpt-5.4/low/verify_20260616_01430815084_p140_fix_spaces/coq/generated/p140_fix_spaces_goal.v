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
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((spacelen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_11 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_12 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((spacelen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((spacelen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((spacelen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_17 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_18 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_19 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_20 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_21 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_22 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_23 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_24 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_25 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_26 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_27 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_28 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_29 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_30 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_31 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_32 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_33 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_34 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_35 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_36 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_37 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_38 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_39 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_40 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_41 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_42 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_43 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_44 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_45 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_46 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_47 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_48 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_49 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_50 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_51 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_52 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_53 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_54 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_55 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_56 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (app ((app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((((k + 1 ) + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((k + 1 ) + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_57 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (app ((app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_58 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_59 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_60 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_61 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (app ((app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> (((k + 1 ) + 1 ) + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_62 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_63 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_64 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_65 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_66 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_67 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen + 1 ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_68 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_69 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_70 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_71 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_72 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_73 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_74 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_75 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_76 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_77 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_78 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_79 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_80 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_81 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_82 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_83 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_84 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_85 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_86 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_87 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_88 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_89 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_90 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_91 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_92 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_93 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_94 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ False ”
.

Definition p140_fix_spaces_safety_wit_95 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_96 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_97 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_98 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k = (Zlength ((fix_spaces_output (l))))) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < len)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) ((fix_spaces_output (l))) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l (fix_spaces_output (l)) ) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k (fix_spaces_output (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_entail_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (fix_spaces_pending (0) (l))) ” 
  &&  “ (0 = (Zlength ((fix_spaces_prefix (0) (l))))) ” 
  &&  “ (0 > 2) ” 
  &&  “ ((0 + 1 ) <= 0) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ((Znth (t) ((fix_spaces_prefix (0) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (fix_spaces_prefix (0) (l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (fix_spaces_pending (0) (l))) ” 
  &&  “ (0 = (Zlength ((fix_spaces_prefix (0) (l))))) ” 
  &&  “ (0 = 2) ” 
  &&  “ ((0 + 2 ) <= 0) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ((Znth (t) ((fix_spaces_prefix (0) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (fix_spaces_prefix (0) (l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (fix_spaces_pending (0) (l))) ” 
  &&  “ (0 = (Zlength ((fix_spaces_prefix (0) (l))))) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((0 + 1 ) <= 0) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ((Znth (t) ((fix_spaces_prefix (0) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (fix_spaces_prefix (0) (l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (fix_spaces_pending (0) (l))) ” 
  &&  “ (0 = (Zlength ((fix_spaces_prefix (0) (l))))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ((Znth (t) ((fix_spaces_prefix (0) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (fix_spaces_prefix (0) (l)) )
  **  (CharArray.undef_seg retval 0 (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_2_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) > 2) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 2) ” 
  &&  “ ((k + 2 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 1) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 0) ” 
  &&  “ (k <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_2_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) > 2) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 2) ” 
  &&  “ ((k + 2 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 1) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 0) ” 
  &&  “ (k <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_2_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) > 2) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 2) ” 
  &&  “ ((k + 2 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 1) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 0) ” 
  &&  “ (k <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_2_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) > 2) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 2) ” 
  &&  “ ((k + 2 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 1) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((spacelen + 1 ) = 0) ” 
  &&  “ (k <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_2_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((k + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 > 2) ” 
  &&  “ (((k + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (k + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((k + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 2) ” 
  &&  “ (((k + 1 ) + 2 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (k + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((k + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 1) ” 
  &&  “ (((k + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (k + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((k + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (k + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_2_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 > 2) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 2) ” 
  &&  “ ((((k + 1 ) + 1 ) + 2 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (((k + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_2_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (app ((app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (((k + 1 ) + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 > 2) ” 
  &&  “ (((((k + 1 ) + 1 ) + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (((k + 1 ) + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (((k + 1 ) + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 2) ” 
  &&  “ (((((k + 1 ) + 1 ) + 1 ) + 2 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (((k + 1 ) + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (((k + 1 ) + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 1) ” 
  &&  “ (((((k + 1 ) + 1 ) + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (((k + 1 ) + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= (((k + 1 ) + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (((k + 1 ) + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_2_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 > 2) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 2) ” 
  &&  “ ((((k + 1 ) + 1 ) + 2 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 1) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (((k + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) ((fix_spaces_prefix ((i + 1 )) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_3_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t_3: Z) , (((0 <= t_3) /\ (t_3 < k)) -> ((Znth (t_3) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_4: Z) , (((0 <= t_4) /\ (t_4 < len)) -> ((Znth (t_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_3_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t_3: Z) , (((0 <= t_3) /\ (t_3 < k)) -> ((Znth (t_3) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_4: Z) , (((0 <= t_4) /\ (t_4 < len)) -> ((Znth (t_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_3_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t_3: Z) , (((0 <= t_3) /\ (t_3 < k)) -> ((Znth (t_3) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_4: Z) , (((0 <= t_4) /\ (t_4 < len)) -> ((Znth (t_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_3_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t_3: Z) , (((0 <= t_3) /\ (t_3 < k)) -> ((Znth (t_3) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_4: Z) , (((0 <= t_4) /\ (t_4 < len)) -> ((Znth (t_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
  ||
  (“ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) ))
.

Definition p140_fix_spaces_entail_wit_4_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t_3: Z) , (((0 <= t_3) /\ (t_3 < k)) -> ((Znth (t_3) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_4: Z) , (((0 <= t_4) /\ (t_4 < len)) -> ((Znth (t_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) = (Zlength ((fix_spaces_output (l))))) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < len)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (k + 1 ))) -> ((Znth (t_2) ((fix_spaces_output (l))) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l (fix_spaces_output (l)) ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) (fix_spaces_output (l)) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_4_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t_3: Z) , (((0 <= t_3) /\ (t_3 < k)) -> ((Znth (t_3) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_4: Z) , (((0 <= t_4) /\ (t_4 < len)) -> ((Znth (t_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_output (l))))) ” 
  &&  “ (((k + 1 ) + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < len)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < ((k + 1 ) + 1 ))) -> ((Znth (t_2) ((fix_spaces_output (l))) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l (fix_spaces_output (l)) ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (fix_spaces_output (l)) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_4_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t_3: Z) , (((0 <= t_3) /\ (t_3 < k)) -> ((Znth (t_3) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_4: Z) , (((0 <= t_4) /\ (t_4 < len)) -> ((Znth (t_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) = (Zlength ((fix_spaces_output (l))))) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < len)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (k + 1 ))) -> ((Znth (t_2) ((fix_spaces_output (l))) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l (fix_spaces_output (l)) ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) (fix_spaces_output (l)) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_4_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t_3: Z) , (((0 <= t_3) /\ (t_3 < k)) -> ((Znth (t_3) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_4: Z) , (((0 <= t_4) /\ (t_4 < len)) -> ((Znth (t_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k = (Zlength ((fix_spaces_output (l))))) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < len)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) ((fix_spaces_output (l))) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l (fix_spaces_output (l)) ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_output (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
.

Definition p140_fix_spaces_return_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k_3: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 = (Zlength ((fix_spaces_output (l))))) ” 
  &&  “ (k_3 <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < len)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k_3)) -> ((Znth (t_2) ((fix_spaces_output (l))) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l (fix_spaces_output (l)) ) ”
  &&  (CharArray.full out (k_3 + 1 ) (app ((fix_spaces_output (l))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (k_3 + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 1 ) )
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
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((text_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i text_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((text_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i text_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((text_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i text_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((text_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i text_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
.

Definition p140_fix_spaces_partial_solve_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
.

Definition p140_fix_spaces_partial_solve_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
.

Definition p140_fix_spaces_partial_solve_wit_11 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_12 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + (((k + 1 ) + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out ((k + 1 ) + 1 ) ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (app ((app ((fix_spaces_prefix (i) (l))) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (i) (l))) ((cons (45) (nil)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (k: Z) (spacelen: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (i) (l))))) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (k <= i) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (i) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (i) (l)) )
.

Definition p140_fix_spaces_partial_solve_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
.

Definition p140_fix_spaces_partial_solve_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
.

Definition p140_fix_spaces_partial_solve_wit_17 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((k + 2 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app ((fix_spaces_prefix (len) (l))) ((cons (95) (nil)))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_18 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (spacelen = (fix_spaces_pending (len) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix (len) (l))))) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ ((k + 1 ) <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) ((fix_spaces_prefix (len) (l))) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < len)) -> ((Znth (t_2) (l) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_prefix (len) (l)) )
.

Definition p140_fix_spaces_partial_solve_wit_19 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (spacelen: Z) (k: Z) (out: Z) ,
  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k = (Zlength ((fix_spaces_output (l))))) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < len)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) ((fix_spaces_output (l))) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l (fix_spaces_output (l)) ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_output (l)) )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k = (Zlength ((fix_spaces_output (l))))) ” 
  &&  “ (k <= len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < len)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) ((fix_spaces_output (l))) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l (fix_spaces_output (l)) ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out k (fix_spaces_output (l)) )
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
Axiom proof_of_p140_fix_spaces_safety_wit_57 : p140_fix_spaces_safety_wit_57.
Axiom proof_of_p140_fix_spaces_safety_wit_58 : p140_fix_spaces_safety_wit_58.
Axiom proof_of_p140_fix_spaces_safety_wit_59 : p140_fix_spaces_safety_wit_59.
Axiom proof_of_p140_fix_spaces_safety_wit_60 : p140_fix_spaces_safety_wit_60.
Axiom proof_of_p140_fix_spaces_safety_wit_61 : p140_fix_spaces_safety_wit_61.
Axiom proof_of_p140_fix_spaces_safety_wit_62 : p140_fix_spaces_safety_wit_62.
Axiom proof_of_p140_fix_spaces_safety_wit_63 : p140_fix_spaces_safety_wit_63.
Axiom proof_of_p140_fix_spaces_safety_wit_64 : p140_fix_spaces_safety_wit_64.
Axiom proof_of_p140_fix_spaces_safety_wit_65 : p140_fix_spaces_safety_wit_65.
Axiom proof_of_p140_fix_spaces_safety_wit_66 : p140_fix_spaces_safety_wit_66.
Axiom proof_of_p140_fix_spaces_safety_wit_67 : p140_fix_spaces_safety_wit_67.
Axiom proof_of_p140_fix_spaces_safety_wit_68 : p140_fix_spaces_safety_wit_68.
Axiom proof_of_p140_fix_spaces_safety_wit_69 : p140_fix_spaces_safety_wit_69.
Axiom proof_of_p140_fix_spaces_safety_wit_70 : p140_fix_spaces_safety_wit_70.
Axiom proof_of_p140_fix_spaces_safety_wit_71 : p140_fix_spaces_safety_wit_71.
Axiom proof_of_p140_fix_spaces_safety_wit_72 : p140_fix_spaces_safety_wit_72.
Axiom proof_of_p140_fix_spaces_safety_wit_73 : p140_fix_spaces_safety_wit_73.
Axiom proof_of_p140_fix_spaces_safety_wit_74 : p140_fix_spaces_safety_wit_74.
Axiom proof_of_p140_fix_spaces_safety_wit_75 : p140_fix_spaces_safety_wit_75.
Axiom proof_of_p140_fix_spaces_safety_wit_76 : p140_fix_spaces_safety_wit_76.
Axiom proof_of_p140_fix_spaces_safety_wit_77 : p140_fix_spaces_safety_wit_77.
Axiom proof_of_p140_fix_spaces_safety_wit_78 : p140_fix_spaces_safety_wit_78.
Axiom proof_of_p140_fix_spaces_safety_wit_79 : p140_fix_spaces_safety_wit_79.
Axiom proof_of_p140_fix_spaces_safety_wit_80 : p140_fix_spaces_safety_wit_80.
Axiom proof_of_p140_fix_spaces_safety_wit_81 : p140_fix_spaces_safety_wit_81.
Axiom proof_of_p140_fix_spaces_safety_wit_82 : p140_fix_spaces_safety_wit_82.
Axiom proof_of_p140_fix_spaces_safety_wit_83 : p140_fix_spaces_safety_wit_83.
Axiom proof_of_p140_fix_spaces_safety_wit_84 : p140_fix_spaces_safety_wit_84.
Axiom proof_of_p140_fix_spaces_safety_wit_85 : p140_fix_spaces_safety_wit_85.
Axiom proof_of_p140_fix_spaces_safety_wit_86 : p140_fix_spaces_safety_wit_86.
Axiom proof_of_p140_fix_spaces_safety_wit_87 : p140_fix_spaces_safety_wit_87.
Axiom proof_of_p140_fix_spaces_safety_wit_88 : p140_fix_spaces_safety_wit_88.
Axiom proof_of_p140_fix_spaces_safety_wit_89 : p140_fix_spaces_safety_wit_89.
Axiom proof_of_p140_fix_spaces_safety_wit_90 : p140_fix_spaces_safety_wit_90.
Axiom proof_of_p140_fix_spaces_safety_wit_91 : p140_fix_spaces_safety_wit_91.
Axiom proof_of_p140_fix_spaces_safety_wit_92 : p140_fix_spaces_safety_wit_92.
Axiom proof_of_p140_fix_spaces_safety_wit_93 : p140_fix_spaces_safety_wit_93.
Axiom proof_of_p140_fix_spaces_safety_wit_94 : p140_fix_spaces_safety_wit_94.
Axiom proof_of_p140_fix_spaces_safety_wit_95 : p140_fix_spaces_safety_wit_95.
Axiom proof_of_p140_fix_spaces_safety_wit_96 : p140_fix_spaces_safety_wit_96.
Axiom proof_of_p140_fix_spaces_safety_wit_97 : p140_fix_spaces_safety_wit_97.
Axiom proof_of_p140_fix_spaces_safety_wit_98 : p140_fix_spaces_safety_wit_98.
Axiom proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2_1 : p140_fix_spaces_entail_wit_2_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2_2 : p140_fix_spaces_entail_wit_2_2.
Axiom proof_of_p140_fix_spaces_entail_wit_2_3 : p140_fix_spaces_entail_wit_2_3.
Axiom proof_of_p140_fix_spaces_entail_wit_2_4 : p140_fix_spaces_entail_wit_2_4.
Axiom proof_of_p140_fix_spaces_entail_wit_2_5 : p140_fix_spaces_entail_wit_2_5.
Axiom proof_of_p140_fix_spaces_entail_wit_2_6 : p140_fix_spaces_entail_wit_2_6.
Axiom proof_of_p140_fix_spaces_entail_wit_2_7 : p140_fix_spaces_entail_wit_2_7.
Axiom proof_of_p140_fix_spaces_entail_wit_2_8 : p140_fix_spaces_entail_wit_2_8.
Axiom proof_of_p140_fix_spaces_entail_wit_3_1 : p140_fix_spaces_entail_wit_3_1.
Axiom proof_of_p140_fix_spaces_entail_wit_3_2 : p140_fix_spaces_entail_wit_3_2.
Axiom proof_of_p140_fix_spaces_entail_wit_3_3 : p140_fix_spaces_entail_wit_3_3.
Axiom proof_of_p140_fix_spaces_entail_wit_3_4 : p140_fix_spaces_entail_wit_3_4.
Axiom proof_of_p140_fix_spaces_entail_wit_4_1 : p140_fix_spaces_entail_wit_4_1.
Axiom proof_of_p140_fix_spaces_entail_wit_4_2 : p140_fix_spaces_entail_wit_4_2.
Axiom proof_of_p140_fix_spaces_entail_wit_4_3 : p140_fix_spaces_entail_wit_4_3.
Axiom proof_of_p140_fix_spaces_entail_wit_4_4 : p140_fix_spaces_entail_wit_4_4.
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
Axiom proof_of_p140_fix_spaces_partial_solve_wit_17 : p140_fix_spaces_partial_solve_wit_17.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_18 : p140_fix_spaces_partial_solve_wit_18.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_19 : p140_fix_spaces_partial_solve_wit_19.

End VC_Correct.
