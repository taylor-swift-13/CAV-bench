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
Require Import p086_anti_shuffle string_bridge.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p086_anti_shuffle -----*)

Definition p086_anti_shuffle_safety_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p086_anti_shuffle_safety_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_3 (retval + 1 ) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "cur_len" ) )) # Int  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_3 (retval + 1 ) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_3 (retval + 1 ) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_6 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p086_anti_shuffle_safety_wit_7 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 (cur_len + 1 ) (app ((anti_cur_prefix (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur0 (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
|--
  “ ((cur_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (cur_len + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_8 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 (cur_len + 1 ) (app ((anti_cur_prefix (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur0 (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p086_anti_shuffle_safety_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ ((out_len + cur_len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + cur_len )) ”
.

Definition p086_anti_shuffle_safety_wit_10 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_11 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p086_anti_shuffle_safety_wit_12 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 ((out_len + cur_len ) + 1 ) (app ((app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l))))))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out0 ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (((out_len + cur_len ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((out_len + cur_len ) + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 ((out_len + cur_len ) + 1 ) (app ((app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l))))))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out0 ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p086_anti_shuffle_safety_wit_14 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 ((out_len + cur_len ) + 1 ) (app ((app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l))))))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out0 ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> ((out_len + cur_len ) + 1 ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_15 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 (cur_len + 1 ) (app ((anti_cur_prefix (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur0 (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> (cur_len + 1 ))
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_16 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((out_len + cur_len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + cur_len )) ”
.

Definition p086_anti_shuffle_safety_wit_17 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_18 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_entail_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_3 (retval + 1 ) )
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((retval + 1 ) = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 = (Zlength ((anti_out_prefix (0) (l))))) ” 
  &&  “ (0 = (Zlength ((anti_cur_prefix (0) (l))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + 0 ) = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + 0 ) <= (retval + 1 )) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full retval_2 0 (anti_out_prefix (0) (l)) )
  **  (CharArray.undef_seg retval_2 0 (retval + 1 ) )
  **  (CharArray.full retval_3 0 (anti_cur_prefix (0) (l)) )
  **  (CharArray.undef_seg retval_3 0 (retval + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_entail_wit_2_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 (cur_len + 1 ) (app ((anti_cur_prefix (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur0 (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((cur_len + 1 ) = (Zlength ((anti_cur_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= (cur_len + 1 )) ” 
  &&  “ ((out_len + (cur_len + 1 ) ) = (i + 1 )) ” 
  &&  “ (out_len <= (i + 1 )) ” 
  &&  “ ((cur_len + 1 ) <= (i + 1 )) ” 
  &&  “ ((out_len + (cur_len + 1 ) ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 out_len (anti_out_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 (cur_len + 1 ) (anti_cur_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg cur0 (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_entail_wit_2_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 ((out_len + cur_len ) + 1 ) (app ((app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l))))))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out0 ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (((out_len + cur_len ) + 1 ) = (Zlength ((anti_out_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 = (Zlength ((anti_cur_prefix ((i + 1 )) (l))))) ” 
  &&  “ (0 <= ((out_len + cur_len ) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((((out_len + cur_len ) + 1 ) + 0 ) = (i + 1 )) ” 
  &&  “ (((out_len + cur_len ) + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((((out_len + cur_len ) + 1 ) + 0 ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 ((out_len + cur_len ) + 1 ) (anti_out_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out0 ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur0 0 (anti_cur_prefix ((i + 1 )) (l)) )
  **  (CharArray.undef_seg cur0 0 cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_return_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 ((out_len + cur_len ) + 1 ) (app ((app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l))))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out0 ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (problem_86_spec l out_l ) ”
  &&  (CharArray.full out0 ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_1_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p086_anti_shuffle_partial_solve_wit_1_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_1 := p086_anti_shuffle_partial_solve_wit_1_pure -> p086_anti_shuffle_partial_solve_wit_1_aux.

Definition p086_anti_shuffle_partial_solve_wit_2_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p086_anti_shuffle_partial_solve_wit_2_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_2 := p086_anti_shuffle_partial_solve_wit_2_pure -> p086_anti_shuffle_partial_solve_wit_2_aux.

Definition p086_anti_shuffle_partial_solve_wit_3_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "cur" ) )) # Ptr  |->_)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p086_anti_shuffle_partial_solve_wit_3_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_3 := p086_anti_shuffle_partial_solve_wit_3_pure -> p086_anti_shuffle_partial_solve_wit_3_aux.

Definition p086_anti_shuffle_partial_solve_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_6 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (((cur0 + (cur_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i cur0 cur_len cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
.

Definition p086_anti_shuffle_partial_solve_wit_7_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength ((anti_cur_prefix (i) (l)))) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_7_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength ((anti_cur_prefix (i) (l)))) = cur_len) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.undef_seg cur0 cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_7 := p086_anti_shuffle_partial_solve_wit_7_pure -> p086_anti_shuffle_partial_solve_wit_7_aux.

Definition p086_anti_shuffle_partial_solve_wit_8_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength ((anti_out_prefix (i) (l)))) = out_len) ” 
  &&  “ ((Zlength ((sort_chars ((anti_cur_prefix (i) (l)))))) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_8_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength ((anti_out_prefix (i) (l)))) = out_len) ” 
  &&  “ ((Zlength ((sort_chars ((anti_cur_prefix (i) (l)))))) = cur_len) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur0 cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_8 := p086_anti_shuffle_partial_solve_wit_8_pure -> p086_anti_shuffle_partial_solve_wit_8_aux.

Definition p086_anti_shuffle_partial_solve_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur0 cur_len cap )
|--
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (((out0 + ((out_len + cur_len ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out0 (out_len + cur_len ) (out_len + cur_len ) cap )
  **  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur0 cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_10_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength ((anti_cur_prefix (i) (l)))) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_10_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength ((anti_cur_prefix (i) (l)))) = cur_len) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 cur_len (anti_cur_prefix (i) (l)) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_10 := p086_anti_shuffle_partial_solve_wit_10_pure -> p086_anti_shuffle_partial_solve_wit_10_aux.

Definition p086_anti_shuffle_partial_solve_wit_11_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength ((anti_out_prefix (i) (l)))) = out_len) ” 
  &&  “ ((Zlength ((sort_chars ((anti_cur_prefix (i) (l)))))) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_11_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength ((anti_out_prefix (i) (l)))) = out_len) ” 
  &&  “ ((Zlength ((sort_chars ((anti_cur_prefix (i) (l)))))) = cur_len) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 out_len (anti_out_prefix (i) (l)) )
  **  (CharArray.undef_seg out0 out_len cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_11 := p086_anti_shuffle_partial_solve_wit_11_pure -> p086_anti_shuffle_partial_solve_wit_11_aux.

Definition p086_anti_shuffle_partial_solve_wit_12_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "out" ) )) # Ptr  |-> out0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (cur0 <> 0) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ (cur_len <= cap) ” 
  &&  “ (0 <= cap) ” 
  &&  “ ((Zlength ((sort_chars ((anti_cur_prefix (i) (l)))))) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_12_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (cur0 <> 0) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ (cur_len <= cap) ” 
  &&  “ (0 <= cap) ” 
  &&  “ ((Zlength ((sort_chars ((anti_cur_prefix (i) (l)))))) = cur_len) ” 
  &&  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full cur0 cur_len (sort_chars ((anti_cur_prefix (i) (l)))) )
  **  (CharArray.undef_seg cur0 cur_len cap )
  **  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_12 := p086_anti_shuffle_partial_solve_wit_12_pure -> p086_anti_shuffle_partial_solve_wit_12_aux.

Definition p086_anti_shuffle_partial_solve_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (cur_len: Z) (out_len: Z) (cur0: Z) (out0: Z) (cap: Z) (i: Z) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.undef_seg out0 (out_len + cur_len ) cap )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (cap = (len + 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_86_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out_len = (Zlength ((anti_out_prefix (i) (l))))) ” 
  &&  “ (cur_len = (Zlength ((anti_cur_prefix (i) (l))))) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) = i) ” 
  &&  “ (out_len <= i) ” 
  &&  “ (cur_len <= i) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ (out0 <> 0) ” 
  &&  “ (cur0 <> 0) ”
  &&  (((out0 + ((out_len + cur_len ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out0 (out_len + cur_len ) (out_len + cur_len ) cap )
  **  (CharArray.full out0 (out_len + cur_len ) (app ((anti_out_prefix (i) (l))) ((sort_chars ((anti_cur_prefix (i) (l)))))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p086_anti_shuffle_safety_wit_1 : p086_anti_shuffle_safety_wit_1.
Axiom proof_of_p086_anti_shuffle_safety_wit_2 : p086_anti_shuffle_safety_wit_2.
Axiom proof_of_p086_anti_shuffle_safety_wit_3 : p086_anti_shuffle_safety_wit_3.
Axiom proof_of_p086_anti_shuffle_safety_wit_4 : p086_anti_shuffle_safety_wit_4.
Axiom proof_of_p086_anti_shuffle_safety_wit_5 : p086_anti_shuffle_safety_wit_5.
Axiom proof_of_p086_anti_shuffle_safety_wit_6 : p086_anti_shuffle_safety_wit_6.
Axiom proof_of_p086_anti_shuffle_safety_wit_7 : p086_anti_shuffle_safety_wit_7.
Axiom proof_of_p086_anti_shuffle_safety_wit_8 : p086_anti_shuffle_safety_wit_8.
Axiom proof_of_p086_anti_shuffle_safety_wit_9 : p086_anti_shuffle_safety_wit_9.
Axiom proof_of_p086_anti_shuffle_safety_wit_10 : p086_anti_shuffle_safety_wit_10.
Axiom proof_of_p086_anti_shuffle_safety_wit_11 : p086_anti_shuffle_safety_wit_11.
Axiom proof_of_p086_anti_shuffle_safety_wit_12 : p086_anti_shuffle_safety_wit_12.
Axiom proof_of_p086_anti_shuffle_safety_wit_13 : p086_anti_shuffle_safety_wit_13.
Axiom proof_of_p086_anti_shuffle_safety_wit_14 : p086_anti_shuffle_safety_wit_14.
Axiom proof_of_p086_anti_shuffle_safety_wit_15 : p086_anti_shuffle_safety_wit_15.
Axiom proof_of_p086_anti_shuffle_safety_wit_16 : p086_anti_shuffle_safety_wit_16.
Axiom proof_of_p086_anti_shuffle_safety_wit_17 : p086_anti_shuffle_safety_wit_17.
Axiom proof_of_p086_anti_shuffle_safety_wit_18 : p086_anti_shuffle_safety_wit_18.
Axiom proof_of_p086_anti_shuffle_entail_wit_1 : p086_anti_shuffle_entail_wit_1.
Axiom proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Axiom proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Axiom proof_of_p086_anti_shuffle_return_wit_1 : p086_anti_shuffle_return_wit_1.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_1_pure : p086_anti_shuffle_partial_solve_wit_1_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_1 : p086_anti_shuffle_partial_solve_wit_1.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_2_pure : p086_anti_shuffle_partial_solve_wit_2_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_2 : p086_anti_shuffle_partial_solve_wit_2.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_3_pure : p086_anti_shuffle_partial_solve_wit_3_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_3 : p086_anti_shuffle_partial_solve_wit_3.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_4 : p086_anti_shuffle_partial_solve_wit_4.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_5 : p086_anti_shuffle_partial_solve_wit_5.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_6 : p086_anti_shuffle_partial_solve_wit_6.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_7_pure : p086_anti_shuffle_partial_solve_wit_7_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_7 : p086_anti_shuffle_partial_solve_wit_7.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_8_pure : p086_anti_shuffle_partial_solve_wit_8_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_8 : p086_anti_shuffle_partial_solve_wit_8.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_9 : p086_anti_shuffle_partial_solve_wit_9.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_10_pure : p086_anti_shuffle_partial_solve_wit_10_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_10 : p086_anti_shuffle_partial_solve_wit_10.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_11_pure : p086_anti_shuffle_partial_solve_wit_11_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_11 : p086_anti_shuffle_partial_solve_wit_11.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_12_pure : p086_anti_shuffle_partial_solve_wit_12_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_12 : p086_anti_shuffle_partial_solve_wit_12.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_13 : p086_anti_shuffle_partial_solve_wit_13.

End VC_Correct.
