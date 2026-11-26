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
Require Import p086_anti_shuffle.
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

(*----- Function p086_anti_shuffle -----*)

Definition p086_anti_shuffle_safety_wit_1 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) ,
  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_2 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) ,
  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  ((( &( "cap" ) )) # Int  |->_)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p086_anti_shuffle_safety_wit_3 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_3 (retval + 1 ) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_4 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  ((( &( "cur_len" ) )) # Int  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_3 (retval + 1 ) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_5 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out_len" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_3 (retval + 1 ) )
  **  ((( &( "cur" ) )) # Ptr  |-> retval_3)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_6 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p086_anti_shuffle_safety_wit_7 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p086_anti_shuffle_safety_wit_8 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur (cur_len + 1 ) (app (cur_l) ((cons ((Znth i (app (in_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((cur_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (cur_len + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_9 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur (cur_len + 1 ) (app (cur_l) ((cons ((Znth i (app (in_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p086_anti_shuffle_safety_wit_10 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur (cur_len + 1 ) (app (cur_l) ((cons ((Znth i (app (in_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((cur_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (cur_len + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_11 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur (cur_len + 1 ) (app (cur_l) ((cons ((Znth i (app (in_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p086_anti_shuffle_safety_wit_12 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ ((out_len + cur_len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + cur_len )) ”
.

Definition p086_anti_shuffle_safety_wit_13 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ ((out_len + cur_len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + cur_len )) ”
.

Definition p086_anti_shuffle_safety_wit_14 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_15 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_16 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p086_anti_shuffle_safety_wit_17 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p086_anti_shuffle_safety_wit_18 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l) (out_l_2))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (((out_len + cur_len ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((out_len + cur_len ) + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_19 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l) (out_l_2))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p086_anti_shuffle_safety_wit_20 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l) (out_l_2))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (((out_len + cur_len ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((out_len + cur_len ) + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_21 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l) (out_l_2))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p086_anti_shuffle_safety_wit_22 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l) (out_l_2))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> ((out_len + cur_len ) + 1 ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_23 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l) (out_l_2))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> ((out_len + cur_len ) + 1 ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_24 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur (cur_len + 1 ) (app (cur_l) ((cons ((Znth i (app (in_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> (cur_len + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_25 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur (cur_len + 1 ) (app (cur_l) ((cons ((Znth i (app (in_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> (cur_len + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p086_anti_shuffle_safety_wit_26 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ ((out_len + cur_len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + cur_len )) ”
.

Definition p086_anti_shuffle_safety_wit_27 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ ((out_len + cur_len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + cur_len )) ”
.

Definition p086_anti_shuffle_safety_wit_28 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_29 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_30 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_safety_wit_31 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p086_anti_shuffle_entail_wit_1 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) (retval_2: Z) (retval_3: Z) ,
  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < in_n)) -> ((Znth (k_2) (in_l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_3 (retval + 1 ) )
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  (EX (rest: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ ((retval + 1 ) = (in_n + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((Zlength (done_in)) = 0) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ ((Zlength (cur_l)) = 0) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = 0) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  ((( &( "n" ) )) # Int  |-> in_n)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full retval_2 0 out_l )
  **  (CharArray.undef_seg retval_2 0 (retval + 1 ) )
  **  (CharArray.full retval_3 0 cur_l )
  **  (CharArray.undef_seg retval_3 0 (retval + 1 ) ))
  ||
  (EX (rest: (@list Z))  (done_prefix: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ ((retval + 1 ) = (in_n + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((Zlength (done_in)) = 0) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ ((Zlength (cur_l)) = 0) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = 0) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  ((( &( "n" ) )) # Int  |-> in_n)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full retval_2 0 out_l )
  **  (CharArray.undef_seg retval_2 0 (retval + 1 ) )
  **  (CharArray.full retval_3 0 cur_l )
  **  (CharArray.undef_seg retval_3 0 (retval + 1 ) ))
.

Definition p086_anti_shuffle_entail_wit_2_1 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix_2: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in_2: (@list Z)) (out_l_2: (@list Z)) (cur_l_2: (@list Z)) (rest_2: (@list Z)) ,
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in_2)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l_2)) = cur_len) ” 
  &&  “ (((Zlength (done_in_2)) + (Zlength (cur_l_2)) ) = i) ” 
  &&  “ (done_in_2 = (app (done_prefix_2) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in_2) ((app (cur_l_2) (rest_2))))) ” 
  &&  “ (anti_shuffle_spec done_in_2 out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l_2) (0)) <> 32)) ”
  &&  (CharArray.full cur (cur_len + 1 ) (app (cur_l_2) ((cons ((Znth i (app (in_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len cap )
|--
  (EX (rest: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= (cur_len + 1 )) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = (cur_len + 1 )) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = (i + 1 )) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (cur_len + 1 ))) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur (cur_len + 1 ) cur_l )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap ))
  ||
  (EX (rest: (@list Z))  (done_prefix: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= (cur_len + 1 )) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = (cur_len + 1 )) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = (i + 1 )) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (cur_len + 1 ))) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur (cur_len + 1 ) cur_l )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap ))
.

Definition p086_anti_shuffle_entail_wit_2_2 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in_2: (@list Z)) (out_l_2: (@list Z)) (cur_l_2: (@list Z)) (rest_2: (@list Z)) ,
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in_2)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l_2)) = cur_len) ” 
  &&  “ (((Zlength (done_in_2)) + (Zlength (cur_l_2)) ) = i) ” 
  &&  “ (done_in_2 = nil) ” 
  &&  “ (in_l = (app (done_in_2) ((app (cur_l_2) (rest_2))))) ” 
  &&  “ (anti_shuffle_spec done_in_2 out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l_2) (0)) <> 32)) ”
  &&  (CharArray.full cur (cur_len + 1 ) (app (cur_l_2) ((cons ((Znth i (app (in_l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l_2 )
  **  (CharArray.undef_seg out out_len cap )
|--
  (EX (rest: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= (cur_len + 1 )) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = (cur_len + 1 )) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = (i + 1 )) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (cur_len + 1 ))) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur (cur_len + 1 ) cur_l )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap ))
  ||
  (EX (rest: (@list Z))  (done_prefix: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= (cur_len + 1 )) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = (cur_len + 1 )) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = (i + 1 )) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (cur_len + 1 ))) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur (cur_len + 1 ) cur_l )
  **  (CharArray.undef_seg cur (cur_len + 1 ) cap ))
.

Definition p086_anti_shuffle_entail_wit_2_3 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix_2: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in_2: (@list Z)) (out_l_2: (@list Z)) (cur_l_2: (@list Z)) (rest_2: (@list Z)) (out_l_3: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l_2 out_l_3 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in_2)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l_2)) = cur_len) ” 
  &&  “ (((Zlength (done_in_2)) + (Zlength (cur_l_2)) ) = i) ” 
  &&  “ (done_in_2 = (app (done_prefix_2) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in_2) ((app (cur_l_2) (rest_2))))) ” 
  &&  “ (anti_shuffle_spec done_in_2 out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l_2) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l_2) (out_l_3))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur cur_len out_l_3 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  (EX (rest: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= in_n) ” 
  &&  “ (0 <= ((out_len + cur_len ) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((Zlength (done_in)) = ((out_len + cur_len ) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = ((out_len + cur_len ) + 1 )) ” 
  &&  “ ((Zlength (cur_l)) = 0) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = (i + 1 )) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((out_len + cur_len ) + 1 ) out_l )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur 0 cur_l )
  **  (CharArray.undef_seg cur 0 cap ))
  ||
  (EX (rest: (@list Z))  (done_prefix: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= in_n) ” 
  &&  “ (0 <= ((out_len + cur_len ) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((Zlength (done_in)) = ((out_len + cur_len ) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = ((out_len + cur_len ) + 1 )) ” 
  &&  “ ((Zlength (cur_l)) = 0) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = (i + 1 )) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((out_len + cur_len ) + 1 ) out_l )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur 0 cur_l )
  **  (CharArray.undef_seg cur 0 cap ))
.

Definition p086_anti_shuffle_entail_wit_2_4 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in_2: (@list Z)) (out_l_2: (@list Z)) (cur_l_2: (@list Z)) (rest_2: (@list Z)) (out_l_3: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l_2 out_l_3 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in_2)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l_2)) = cur_len) ” 
  &&  “ (((Zlength (done_in_2)) + (Zlength (cur_l_2)) ) = i) ” 
  &&  “ (done_in_2 = nil) ” 
  &&  “ (in_l = (app (done_in_2) ((app (cur_l_2) (rest_2))))) ” 
  &&  “ (anti_shuffle_spec done_in_2 out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l_2) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l_2) (out_l_3))) ((cons (32) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur cur_len out_l_3 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  (EX (rest: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= in_n) ” 
  &&  “ (0 <= ((out_len + cur_len ) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((Zlength (done_in)) = ((out_len + cur_len ) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = ((out_len + cur_len ) + 1 )) ” 
  &&  “ ((Zlength (cur_l)) = 0) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = (i + 1 )) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((out_len + cur_len ) + 1 ) out_l )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur 0 cur_l )
  **  (CharArray.undef_seg cur 0 cap ))
  ||
  (EX (rest: (@list Z))  (done_prefix: (@list Z))  (cur_l: (@list Z))  (out_l: (@list Z))  (done_in: (@list Z)) ,
  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= in_n) ” 
  &&  “ (0 <= ((out_len + cur_len ) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((Zlength (done_in)) = ((out_len + cur_len ) + 1 )) ” 
  &&  “ ((Zlength (out_l)) = ((out_len + cur_len ) + 1 )) ” 
  &&  “ ((Zlength (cur_l)) = 0) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = (i + 1 )) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((out_len + cur_len ) + 1 ) out_l )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full cur 0 cur_l )
  **  (CharArray.undef_seg cur 0 cap ))
.

Definition p086_anti_shuffle_return_wit_1 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l_2: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_3: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_3 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l_2 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < cur_len)) -> ((Znth (k_2) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l_2) (out_l_3))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (anti_shuffle_spec in_l out_l ) ” 
  &&  “ ((Zlength (out_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out (in_n + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_return_wit_2 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l_2: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_3: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_3 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l_2 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < cur_len)) -> ((Znth (k_2) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out ((out_len + cur_len ) + 1 ) (app ((app (out_l_2) (out_l_3))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out ((out_len + cur_len ) + 1 ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (anti_shuffle_spec in_l out_l ) ” 
  &&  “ ((Zlength (out_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out (in_n + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_1_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) ,
  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < in_n)) -> ((Znth (k_2) (in_l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
|--
  “ (0 <= in_n) ” 
  &&  “ (in_n < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
.

Definition p086_anti_shuffle_partial_solve_wit_1_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) ,
  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < in_n)) -> ((Znth (k_2) (in_l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
|--
  “ (0 <= in_n) ” 
  &&  “ (in_n < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < in_n)) -> ((Znth (k_2) (in_l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_1 := p086_anti_shuffle_partial_solve_wit_1_pure -> p086_anti_shuffle_partial_solve_wit_1_aux.

Definition p086_anti_shuffle_partial_solve_wit_2_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) ,
  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition p086_anti_shuffle_partial_solve_wit_2_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) ,
  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_2 := p086_anti_shuffle_partial_solve_wit_2_pure -> p086_anti_shuffle_partial_solve_wit_2_aux.

Definition p086_anti_shuffle_partial_solve_wit_3_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  ((( &( "cur" ) )) # Ptr  |->_)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "cap" ) )) # Int  |-> (retval + 1 ))
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition p086_anti_shuffle_partial_solve_wit_3_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (retval = in_n) ” 
  &&  “ (0 <= in_n) ” 
  &&  “ ((in_n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (in_l)) = in_n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < in_n)) -> ((Znth (k) (in_l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
.

Definition p086_anti_shuffle_partial_solve_wit_3 := p086_anti_shuffle_partial_solve_wit_3_pure -> p086_anti_shuffle_partial_solve_wit_3_aux.

Definition p086_anti_shuffle_partial_solve_wit_4 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (in_l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_5 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (in_l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_6 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (in_l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_7 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((cur + (cur_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i cur cur_len cur_len cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
.

Definition p086_anti_shuffle_partial_solve_wit_8 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (in_l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_9 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((cur + (cur_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i cur cur_len cur_len cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
.

Definition p086_anti_shuffle_partial_solve_wit_10_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_10_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len cur_l )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_10 := p086_anti_shuffle_partial_solve_wit_10_pure -> p086_anti_shuffle_partial_solve_wit_10_aux.

Definition p086_anti_shuffle_partial_solve_wit_11_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_11_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) ,
  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len cur_l )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_11 := p086_anti_shuffle_partial_solve_wit_11_pure -> p086_anti_shuffle_partial_solve_wit_11_aux.

Definition p086_anti_shuffle_partial_solve_wit_12_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_12_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = cur_len) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_12 := p086_anti_shuffle_partial_solve_wit_12_pure -> p086_anti_shuffle_partial_solve_wit_12_aux.

Definition p086_anti_shuffle_partial_solve_wit_13_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_13_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = cur_len) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_13 := p086_anti_shuffle_partial_solve_wit_13_pure -> p086_anti_shuffle_partial_solve_wit_13_aux.

Definition p086_anti_shuffle_partial_solve_wit_14 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((out + ((out_len + cur_len ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (out_len + cur_len ) (out_len + cur_len ) cap )
  **  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_15 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (done_prefix: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (done_in: (@list Z)) (out_l: (@list Z)) (cur_l: (@list Z)) (rest: (@list Z)) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ ((Znth i (app (in_l) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((out + ((out_len + cur_len ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (out_len + cur_len ) (out_len + cur_len ) cap )
  **  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_16_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) ,
  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_16_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) ,
  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len cur_l )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_16 := p086_anti_shuffle_partial_solve_wit_16_pure -> p086_anti_shuffle_partial_solve_wit_16_aux.

Definition p086_anti_shuffle_partial_solve_wit_17_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) ,
  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_17_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) ,
  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len cur_l )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len cur_l )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_17 := p086_anti_shuffle_partial_solve_wit_17_pure -> p086_anti_shuffle_partial_solve_wit_17_aux.

Definition p086_anti_shuffle_partial_solve_wit_18_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l_2 )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_18_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = cur_len) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_18 := p086_anti_shuffle_partial_solve_wit_18_pure -> p086_anti_shuffle_partial_solve_wit_18_aux.

Definition p086_anti_shuffle_partial_solve_wit_19_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l_2 )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_19_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((out_len + cur_len ) <= cap) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = cur_len) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out out_len out_l )
  **  (CharArray.undef_seg out out_len cap )
  **  (CharArray.full cur cur_len out_l_2 )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_19 := p086_anti_shuffle_partial_solve_wit_19_pure -> p086_anti_shuffle_partial_solve_wit_19_aux.

Definition p086_anti_shuffle_partial_solve_wit_20_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l_2: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l_2) (out_l)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (cur_len >= 0) ” 
  &&  “ (cap >= cur_len) ” 
  &&  “ ((Zlength (out_l)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_20_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l_2: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l_2) (out_l)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (cur_len >= 0) ” 
  &&  “ (cap >= cur_len) ” 
  &&  “ ((Zlength (out_l)) = cur_len) ” 
  &&  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l )
  **  (CharArray.full out (out_len + cur_len ) (app (out_l_2) (out_l)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_20 := p086_anti_shuffle_partial_solve_wit_20_pure -> p086_anti_shuffle_partial_solve_wit_20_aux.

Definition p086_anti_shuffle_partial_solve_wit_21_pure := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l_2: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l_2) (out_l)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l )
  **  ((( &( "n" ) )) # Int  |-> in_n)
  **  ((( &( "cap" ) )) # Int  |-> cap)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + cur_len ))
  **  ((( &( "cur_len" ) )) # Int  |-> cur_len)
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (cur_len >= 0) ” 
  &&  “ (cap >= cur_len) ” 
  &&  “ ((Zlength (out_l)) = cur_len) ”
.

Definition p086_anti_shuffle_partial_solve_wit_21_aux := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l_2: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l: (@list Z)) ,
  “ (sort_char_array_spec cur_l out_l ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l_2) (out_l)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full cur cur_len out_l )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (cur_len >= 0) ” 
  &&  “ (cap >= cur_len) ” 
  &&  “ ((Zlength (out_l)) = cur_len) ” 
  &&  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l_2 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full cur cur_len out_l )
  **  (CharArray.full out (out_len + cur_len ) (app (out_l_2) (out_l)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_21 := p086_anti_shuffle_partial_solve_wit_21_pure -> p086_anti_shuffle_partial_solve_wit_21_aux.

Definition p086_anti_shuffle_partial_solve_wit_22 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = nil) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((out + ((out_len + cur_len ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (out_len + cur_len ) (out_len + cur_len ) cap )
  **  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Definition p086_anti_shuffle_partial_solve_wit_23 := 
forall (s_pre: Z) (in_n: Z) (in_l: (@list Z)) (cur: Z) (out: Z) (rest: (@list Z)) (done_prefix: (@list Z)) (cur_l: (@list Z)) (out_l: (@list Z)) (done_in: (@list Z)) (cur_len: Z) (out_len: Z) (i: Z) (cap: Z) (out_l_2: (@list Z)) ,
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.undef_seg out (out_len + cur_len ) cap )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
|--
  “ (0 <= (out_len + cur_len )) ” 
  &&  “ (sort_char_array_spec cur_l out_l_2 ) ” 
  &&  “ (0 <= (in_n + 1 )) ” 
  &&  “ (i >= in_n) ” 
  &&  “ (cap = (in_n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= in_n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (0 <= cur_len) ” 
  &&  “ ((Zlength (done_in)) = out_len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ ((Zlength (cur_l)) = cur_len) ” 
  &&  “ (((Zlength (done_in)) + (Zlength (cur_l)) ) = i) ” 
  &&  “ (done_in = (app (done_prefix) ((cons (32) (nil))))) ” 
  &&  “ (in_l = (app (done_in) ((app (cur_l) (rest))))) ” 
  &&  “ (anti_shuffle_spec done_in out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < cur_len)) -> ((Znth (k) (cur_l) (0)) <> 32)) ”
  &&  (((out + ((out_len + cur_len ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (out_len + cur_len ) (out_len + cur_len ) cap )
  **  (CharArray.full out (out_len + cur_len ) (app (out_l) (out_l_2)) )
  **  (CharArray.full s_pre (in_n + 1 ) (app (in_l) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg cur cur_len cap )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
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
Axiom proof_of_p086_anti_shuffle_safety_wit_19 : p086_anti_shuffle_safety_wit_19.
Axiom proof_of_p086_anti_shuffle_safety_wit_20 : p086_anti_shuffle_safety_wit_20.
Axiom proof_of_p086_anti_shuffle_safety_wit_21 : p086_anti_shuffle_safety_wit_21.
Axiom proof_of_p086_anti_shuffle_safety_wit_22 : p086_anti_shuffle_safety_wit_22.
Axiom proof_of_p086_anti_shuffle_safety_wit_23 : p086_anti_shuffle_safety_wit_23.
Axiom proof_of_p086_anti_shuffle_safety_wit_24 : p086_anti_shuffle_safety_wit_24.
Axiom proof_of_p086_anti_shuffle_safety_wit_25 : p086_anti_shuffle_safety_wit_25.
Axiom proof_of_p086_anti_shuffle_safety_wit_26 : p086_anti_shuffle_safety_wit_26.
Axiom proof_of_p086_anti_shuffle_safety_wit_27 : p086_anti_shuffle_safety_wit_27.
Axiom proof_of_p086_anti_shuffle_safety_wit_28 : p086_anti_shuffle_safety_wit_28.
Axiom proof_of_p086_anti_shuffle_safety_wit_29 : p086_anti_shuffle_safety_wit_29.
Axiom proof_of_p086_anti_shuffle_safety_wit_30 : p086_anti_shuffle_safety_wit_30.
Axiom proof_of_p086_anti_shuffle_safety_wit_31 : p086_anti_shuffle_safety_wit_31.
Axiom proof_of_p086_anti_shuffle_entail_wit_1 : p086_anti_shuffle_entail_wit_1.
Axiom proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Axiom proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Axiom proof_of_p086_anti_shuffle_entail_wit_2_3 : p086_anti_shuffle_entail_wit_2_3.
Axiom proof_of_p086_anti_shuffle_entail_wit_2_4 : p086_anti_shuffle_entail_wit_2_4.
Axiom proof_of_p086_anti_shuffle_return_wit_1 : p086_anti_shuffle_return_wit_1.
Axiom proof_of_p086_anti_shuffle_return_wit_2 : p086_anti_shuffle_return_wit_2.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_1_pure : p086_anti_shuffle_partial_solve_wit_1_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_1 : p086_anti_shuffle_partial_solve_wit_1.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_2_pure : p086_anti_shuffle_partial_solve_wit_2_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_2 : p086_anti_shuffle_partial_solve_wit_2.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_3_pure : p086_anti_shuffle_partial_solve_wit_3_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_3 : p086_anti_shuffle_partial_solve_wit_3.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_4 : p086_anti_shuffle_partial_solve_wit_4.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_5 : p086_anti_shuffle_partial_solve_wit_5.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_6 : p086_anti_shuffle_partial_solve_wit_6.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_7 : p086_anti_shuffle_partial_solve_wit_7.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_8 : p086_anti_shuffle_partial_solve_wit_8.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_9 : p086_anti_shuffle_partial_solve_wit_9.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_10_pure : p086_anti_shuffle_partial_solve_wit_10_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_10 : p086_anti_shuffle_partial_solve_wit_10.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_11_pure : p086_anti_shuffle_partial_solve_wit_11_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_11 : p086_anti_shuffle_partial_solve_wit_11.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_12_pure : p086_anti_shuffle_partial_solve_wit_12_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_12 : p086_anti_shuffle_partial_solve_wit_12.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_13_pure : p086_anti_shuffle_partial_solve_wit_13_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_13 : p086_anti_shuffle_partial_solve_wit_13.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_14 : p086_anti_shuffle_partial_solve_wit_14.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_15 : p086_anti_shuffle_partial_solve_wit_15.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_16_pure : p086_anti_shuffle_partial_solve_wit_16_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_16 : p086_anti_shuffle_partial_solve_wit_16.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_17_pure : p086_anti_shuffle_partial_solve_wit_17_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_17 : p086_anti_shuffle_partial_solve_wit_17.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_18_pure : p086_anti_shuffle_partial_solve_wit_18_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_18 : p086_anti_shuffle_partial_solve_wit_18.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_19_pure : p086_anti_shuffle_partial_solve_wit_19_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_19 : p086_anti_shuffle_partial_solve_wit_19.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_20_pure : p086_anti_shuffle_partial_solve_wit_20_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_20 : p086_anti_shuffle_partial_solve_wit_20.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_21_pure : p086_anti_shuffle_partial_solve_wit_21_pure.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_21 : p086_anti_shuffle_partial_solve_wit_21.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_22 : p086_anti_shuffle_partial_solve_wit_22.
Axiom proof_of_p086_anti_shuffle_partial_solve_wit_23 : p086_anti_shuffle_partial_solve_wit_23.

End VC_Correct.
