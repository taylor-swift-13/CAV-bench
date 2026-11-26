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
Require Import string_bridge p132_is_nested.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p132_is_nested -----*)

Definition p132_is_nested_safety_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "state" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p132_is_nested_safety_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p132_is_nested_safety_wit_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p132_is_nested_safety_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (state = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (91 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 91) ”
.

Definition p132_is_nested_safety_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr = 91) ” 
  &&  “ (state = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p132_is_nested_safety_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p132_is_nested_safety_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (91 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 91) ”
.

Definition p132_is_nested_safety_wit_8 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr = 91) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p132_is_nested_safety_wit_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p132_is_nested_safety_wit_10 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (93 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 93) ”
.

Definition p132_is_nested_safety_wit_11 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr = 93) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p132_is_nested_safety_wit_12 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p132_is_nested_safety_wit_13 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (state = 3) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (93 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 93) ”
.

Definition p132_is_nested_safety_wit_14 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr = 93) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p132_is_nested_safety_wit_15 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_16 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p132_is_nested_safety_wit_17 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) ,
  “ (state = 4) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p132_is_nested_safety_wit_18 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) ,
  “ (state <> 4) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p132_is_nested_entail_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 4) ” 
  &&  “ (0 = (subseq_state_prefix (0) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr = 91) ” 
  &&  “ (state = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (1 = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr <> 91) ” 
  &&  “ (state = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr = 91) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 2) ” 
  &&  “ (2 <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (2 = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr <> 91) ” 
  &&  “ (state = 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr = 93) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 3) ” 
  &&  “ (3 <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (3 = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr <> 93) ” 
  &&  “ (state = 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr = 93) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 4) ” 
  &&  “ (4 <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (4 = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_8 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (chr <> 93) ” 
  &&  “ (state = 3) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_3_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (state <> 3) ” 
  &&  “ (state <> 2) ” 
  &&  “ (state <> 1) ” 
  &&  “ (state <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_entail_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (state: Z) (chr: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (chr = (Znth (i) (l) (0))) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_return_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) ,
  “ (state <> 4) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_132_spec l 0 ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_return_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) ,
  “ (state = 4) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_132_spec l 1 ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_partial_solve_wit_1_pure := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p132_is_nested_partial_solve_wit_1_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p132_is_nested_partial_solve_wit_1 := p132_is_nested_partial_solve_wit_1_pure -> p132_is_nested_partial_solve_wit_1_aux.

Definition p132_is_nested_partial_solve_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((str_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p132_is_nested_safety_wit_1 : p132_is_nested_safety_wit_1.
Axiom proof_of_p132_is_nested_safety_wit_2 : p132_is_nested_safety_wit_2.
Axiom proof_of_p132_is_nested_safety_wit_3 : p132_is_nested_safety_wit_3.
Axiom proof_of_p132_is_nested_safety_wit_4 : p132_is_nested_safety_wit_4.
Axiom proof_of_p132_is_nested_safety_wit_5 : p132_is_nested_safety_wit_5.
Axiom proof_of_p132_is_nested_safety_wit_6 : p132_is_nested_safety_wit_6.
Axiom proof_of_p132_is_nested_safety_wit_7 : p132_is_nested_safety_wit_7.
Axiom proof_of_p132_is_nested_safety_wit_8 : p132_is_nested_safety_wit_8.
Axiom proof_of_p132_is_nested_safety_wit_9 : p132_is_nested_safety_wit_9.
Axiom proof_of_p132_is_nested_safety_wit_10 : p132_is_nested_safety_wit_10.
Axiom proof_of_p132_is_nested_safety_wit_11 : p132_is_nested_safety_wit_11.
Axiom proof_of_p132_is_nested_safety_wit_12 : p132_is_nested_safety_wit_12.
Axiom proof_of_p132_is_nested_safety_wit_13 : p132_is_nested_safety_wit_13.
Axiom proof_of_p132_is_nested_safety_wit_14 : p132_is_nested_safety_wit_14.
Axiom proof_of_p132_is_nested_safety_wit_15 : p132_is_nested_safety_wit_15.
Axiom proof_of_p132_is_nested_safety_wit_16 : p132_is_nested_safety_wit_16.
Axiom proof_of_p132_is_nested_safety_wit_17 : p132_is_nested_safety_wit_17.
Axiom proof_of_p132_is_nested_safety_wit_18 : p132_is_nested_safety_wit_18.
Axiom proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Axiom proof_of_p132_is_nested_entail_wit_2 : p132_is_nested_entail_wit_2.
Axiom proof_of_p132_is_nested_entail_wit_3_1 : p132_is_nested_entail_wit_3_1.
Axiom proof_of_p132_is_nested_entail_wit_3_2 : p132_is_nested_entail_wit_3_2.
Axiom proof_of_p132_is_nested_entail_wit_3_3 : p132_is_nested_entail_wit_3_3.
Axiom proof_of_p132_is_nested_entail_wit_3_4 : p132_is_nested_entail_wit_3_4.
Axiom proof_of_p132_is_nested_entail_wit_3_5 : p132_is_nested_entail_wit_3_5.
Axiom proof_of_p132_is_nested_entail_wit_3_6 : p132_is_nested_entail_wit_3_6.
Axiom proof_of_p132_is_nested_entail_wit_3_7 : p132_is_nested_entail_wit_3_7.
Axiom proof_of_p132_is_nested_entail_wit_3_8 : p132_is_nested_entail_wit_3_8.
Axiom proof_of_p132_is_nested_entail_wit_3_9 : p132_is_nested_entail_wit_3_9.
Axiom proof_of_p132_is_nested_entail_wit_4 : p132_is_nested_entail_wit_4.
Axiom proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Axiom proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Axiom proof_of_p132_is_nested_partial_solve_wit_1_pure : p132_is_nested_partial_solve_wit_1_pure.
Axiom proof_of_p132_is_nested_partial_solve_wit_1 : p132_is_nested_partial_solve_wit_1.
Axiom proof_of_p132_is_nested_partial_solve_wit_2 : p132_is_nested_partial_solve_wit_2.

End VC_Correct.
