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
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_7 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ ((spacelen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_8 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_9 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_10 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_11 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_12 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_13 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_14 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_15 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_16 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_17 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l1 )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_18 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l1) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_19 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l1) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_20 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_21 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_22 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_23 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_24 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_25 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_26 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l1) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_27 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_28 := 
forall (l: (@list Z)) (out_l2: (@list Z)) (n: Z) (i: Z) (k: Z) (spacelen: Z) (c: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ ((Zlength (out_l2)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l2) ((cons ((signed_last_nbits (c) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_29 := 
forall (l: (@list Z)) (out_l2: (@list Z)) (n: Z) (i: Z) (k: Z) (spacelen: Z) (c: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ ((Zlength (out_l2)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l2) ((cons ((signed_last_nbits (c) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_30 := 
forall (l: (@list Z)) (out_l2: (@list Z)) (n: Z) (i: Z) (k: Z) (spacelen: Z) (c: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ ((Zlength (out_l2)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l2) ((cons ((signed_last_nbits (c) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_31 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_32 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_33 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_34 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_35 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_36 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_37 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_38 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_39 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_40 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l1 )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_41 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l1) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_42 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l1) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_43 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_44 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_45 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_46 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_47 := 
forall (l: (@list Z)) (out_l_final: (@list Z)) (i: Z) (n: Z) (k: Z) (spacelen: Z) (out: Z) (text: Z) ,
  “ (i = n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((Zlength (out_l_final)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_final)))) -> ((Znth (j) (out_l_final) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l out_l_final ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.seg out 0 k out_l_final )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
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
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + (flush_spaces_len (0)) ) <= retval) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (0) (l)) out_l 0 ) ”
  &&  (CharArray.seg retval_2 0 0 out_l )
  **  (CharArray.undef_seg retval_2 0 (retval + 1 ) )
  **  (CharArray.full text_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_2 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l)))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
|--
  EX (out_l1: (@list Z)) ,
  “ (n < INT_MAX) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) out_l1 )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_3_1 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l)))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  EX (out_l2: (@list Z)) ,
  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ ((Zlength (out_l2)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 k out_l2 )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_3_2 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l)))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l2: (@list Z)) ,
  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ ((Zlength (out_l2)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) out_l2 )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_3_3 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l1)))) -> ((Znth (j_2) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l1) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l2: (@list Z))  (c: Z) ,
  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ (0 = 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ ((Zlength (out_l2)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.seg out 0 (k + 1 ) out_l2 )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_3_4 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l)))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l2: (@list Z)) ,
  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ ((Zlength (out_l2)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) out_l2 )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_4_1 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l_2)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_2)))) -> ((Znth (j) (out_l_2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l_2 spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l_2 )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ ((k + (flush_spaces_len ((spacelen + 1 ))) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) ((i + 1 )) (l)) out_l (spacelen + 1 ) ) ”
  &&  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_4_2 := 
forall (l: (@list Z)) (out_l2: (@list Z)) (n: Z) (i: Z) (k: Z) (spacelen: Z) (c: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ ((Zlength (out_l2)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l2)))) -> ((Znth (j_2) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l2) ((cons ((signed_last_nbits (c) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((i + 1 ) < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= (i + 1 )) ” 
  &&  “ (((k + 1 ) + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) ((i + 1 )) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) out_l )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_5 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l)))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l1: (@list Z)) ,
  “ (n < INT_MAX) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) out_l1 )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_6 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l1)))) -> ((Znth (j_2) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l1) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l2: (@list Z)) ,
  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ ((Zlength (out_l2)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 (k + 1 ) out_l2 )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_7_1 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l)))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l_final: (@list Z)) ,
  “ (i = n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((Zlength (out_l_final)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_final)))) -> ((Znth (j) (out_l_final) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l out_l_final ) ”
  &&  (CharArray.seg out 0 (k + 1 ) out_l_final )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_7_2 := 
forall (l: (@list Z)) (out_l2: (@list Z)) (n: Z) (i: Z) (k: Z) (out: Z) (text: Z) ,
  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ ((Zlength (out_l2)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l2)))) -> ((Znth (j_2) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 k out_l2 )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l_final: (@list Z))  (spacelen: Z) ,
  “ (i = n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((Zlength (out_l_final)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_final)))) -> ((Znth (j) (out_l_final) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l out_l_final ) ”
  &&  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.seg out 0 k out_l_final )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_7_3 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l)))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 (k + 1 ) (app (out_l) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l_final: (@list Z)) ,
  “ (i = n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((Zlength (out_l_final)) = (k + 1 )) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_final)))) -> ((Znth (j) (out_l_final) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l out_l_final ) ”
  &&  (CharArray.seg out 0 (k + 1 ) out_l_final )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_7_4 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (Zlength (out_l)))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l_final: (@list Z)) ,
  “ (i = n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((Zlength (out_l_final)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_final)))) -> ((Znth (j) (out_l_final) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l out_l_final ) ”
  &&  (CharArray.seg out 0 k out_l_final )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_return_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out_l_final: (@list Z)) (i: Z) (n: Z) (k_2: Z) (spacelen: Z) (out: Z) (text: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i = n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((Zlength (out_l_final)) = k_2) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_final)))) -> ((Znth (j) (out_l_final) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l out_l_final ) ”
  &&  (CharArray.seg out 0 (k_2 + 1 ) (app (out_l_final) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (k_2 + 1 ) (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < out_len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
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
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (((text + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i text i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_4 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_5 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_6 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 k out_l1 )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.seg out 0 k out_l1 )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_7 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.seg out 0 k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_8 := 
forall (l: (@list Z)) (out_l2: (@list Z)) (n: Z) (i: Z) (k: Z) (spacelen: Z) (c: Z) (out: Z) (text: Z) ,
  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ ((Zlength (out_l2)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (CharArray.seg out 0 k out_l2 )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ ((Zlength (out_l2)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l2)))) -> ((Znth (j) (out_l2) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l2 0 ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.seg out 0 k out_l2 )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_9 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_10 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_11 := 
forall (l: (@list Z)) (out_l1: (@list Z)) (n: Z) (k: Z) (spacelen: Z) (i: Z) (out: Z) (text: Z) ,
  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (CharArray.seg out 0 k out_l1 )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ ((Zlength (out_l1)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l1)))) -> ((Znth (j) (out_l1) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l1 1 ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.seg out 0 k out_l1 )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_12 := 
forall (l: (@list Z)) (text: Z) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (n: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (CharArray.seg out 0 k out_l )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (i < INT_MAX) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ ((k + (flush_spaces_len (spacelen)) ) <= n) ” 
  &&  “ ((Zlength (out_l)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l)))) -> ((Znth (j) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_140_acc_spec (sublist (0) (i) (l)) out_l spacelen ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.seg out 0 k out_l )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_13 := 
forall (l: (@list Z)) (out_l_final: (@list Z)) (i: Z) (n: Z) (k: Z) (spacelen: Z) (out: Z) (text: Z) ,
  “ (i = n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((Zlength (out_l_final)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_final)))) -> ((Znth (j) (out_l_final) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l out_l_final ) ”
  &&  (CharArray.seg out 0 k out_l_final )
  **  (CharArray.undef_seg out k (n + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (i = n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= n) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((Zlength (out_l_final)) = k) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (Zlength (out_l_final)))) -> ((Znth (j) (out_l_final) (0)) <> 0)) ” 
  &&  “ (problem_140_spec l out_l_final ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.seg out 0 k out_l_final )
  **  (CharArray.full text (n + 1 ) (app (l) ((cons (0) (nil)))) )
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
Axiom proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2 : p140_fix_spaces_entail_wit_2.
Axiom proof_of_p140_fix_spaces_entail_wit_3_1 : p140_fix_spaces_entail_wit_3_1.
Axiom proof_of_p140_fix_spaces_entail_wit_3_2 : p140_fix_spaces_entail_wit_3_2.
Axiom proof_of_p140_fix_spaces_entail_wit_3_3 : p140_fix_spaces_entail_wit_3_3.
Axiom proof_of_p140_fix_spaces_entail_wit_3_4 : p140_fix_spaces_entail_wit_3_4.
Axiom proof_of_p140_fix_spaces_entail_wit_4_1 : p140_fix_spaces_entail_wit_4_1.
Axiom proof_of_p140_fix_spaces_entail_wit_4_2 : p140_fix_spaces_entail_wit_4_2.
Axiom proof_of_p140_fix_spaces_entail_wit_5 : p140_fix_spaces_entail_wit_5.
Axiom proof_of_p140_fix_spaces_entail_wit_6 : p140_fix_spaces_entail_wit_6.
Axiom proof_of_p140_fix_spaces_entail_wit_7_1 : p140_fix_spaces_entail_wit_7_1.
Axiom proof_of_p140_fix_spaces_entail_wit_7_2 : p140_fix_spaces_entail_wit_7_2.
Axiom proof_of_p140_fix_spaces_entail_wit_7_3 : p140_fix_spaces_entail_wit_7_3.
Axiom proof_of_p140_fix_spaces_entail_wit_7_4 : p140_fix_spaces_entail_wit_7_4.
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

End VC_Correct.
