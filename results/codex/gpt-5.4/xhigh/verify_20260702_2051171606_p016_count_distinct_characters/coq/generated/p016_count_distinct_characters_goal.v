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
Require Import p016_count_distinct_characters.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p016_count_distinct_characters -----*)

Definition p016_count_distinct_characters_safety_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "count" ) )) # Int  |->_)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "seen" ) )) # Int  |->_)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (Znth (i) (l) (0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p016_count_distinct_characters_safety_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (c >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (Znth (i) (l) (0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p016_count_distinct_characters_safety_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (c <= 90) ” 
  &&  “ (c >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (Znth (i) (l) (0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((c + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (c + 32 )) ”
.

Definition p016_count_distinct_characters_safety_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (c <= 90) ” 
  &&  “ (c >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (Znth (i) (l) (0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p016_count_distinct_characters_safety_wit_8 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state 0 i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (Znth (j) (l) (0))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p016_count_distinct_characters_safety_wit_10 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (Znth (j) (l) (0))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p016_count_distinct_characters_safety_wit_11 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d <= 90) ” 
  &&  “ (d >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (Znth (j) (l) (0))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((d + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (d + 32 )) ”
.

Definition p016_count_distinct_characters_safety_wit_12 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d <= 90) ” 
  &&  “ (d >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (Znth (j) (l) (0))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p016_count_distinct_characters_safety_wit_13 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d = c) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_14 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state (j + 1 ) i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_15 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (c: Z) (seen: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_16 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (c: Z) (seen: Z) ,
  “ (seen = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_17 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (c: Z) (seen: Z) ,
  “ (seen = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_18 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (c: Z) (seen: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (i + 1 )) ” 
  &&  “ (count = (count_distinct_lower_upto ((i + 1 )) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p016_count_distinct_characters_entail_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (count_distinct_lower_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth (i) (l) (0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_3_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (c <= 90) ” 
  &&  “ (c >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (Znth (i) (l) (0))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ ((c + 32 ) = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_3_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (c < 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (Znth (i) (l) (0))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_3_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (c > 90) ” 
  &&  “ (c >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (Znth (i) (l) (0))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state 0 i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (seen: Z) (c: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state 0 i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state 0 i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (seen: Z) (c: Z) (count: Z) (j: Z) (i: Z) ,
  “ (j < i) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = (Znth (j) (l) (0))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_7_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d <= 90) ” 
  &&  “ (d >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (Znth (j) (l) (0))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ ((d + 32 ) = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_7_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d < 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (Znth (j) (l) (0))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_7_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d > 90) ” 
  &&  “ (d >= 65) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (Znth (j) (l) (0))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_8_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d = c) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state (j + 1 ) i l c 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_8_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (d <> c) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state (j + 1 ) i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (j: Z) (count: Z) (c: Z) (d: Z) (seen: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (d = (lower ((Znth (j) (l) (0))))) ” 
  &&  “ (lower_seen_state (j + 1 ) i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state (j + 1 ) i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_10 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (seen: Z) (c: Z) (count: Z) (j: Z) (i: Z) ,
  “ (j >= i) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_11 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (c: Z) (seen: Z) ,
  “ (seen = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_distinct_lower_upto ((i + 1 )) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_12_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (seen: Z) (c: Z) (count: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (seen = 0) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (i + 1 )) ” 
  &&  “ (count = (count_distinct_lower_upto ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (i + 1 )) ” 
  &&  “ (count = (count_distinct_lower_upto ((i + 1 )) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_12_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (c: Z) (seen: Z) ,
  “ (seen <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (i + 1 )) ” 
  &&  “ (count = (count_distinct_lower_upto ((i + 1 )) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_13 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) (c: Z) (seen: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (i + 1 )) ” 
  &&  “ (count = (count_distinct_lower_upto ((i + 1 )) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state i i l c seen ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (i + 1 )) ” 
  &&  “ (count = (count_distinct_lower_upto ((i + 1 )) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_14 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= len) ” 
  &&  “ (count = (count_distinct_lower_upto (len) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_return_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (count: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= len) ” 
  &&  “ (count = (count_distinct_lower_upto (len) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (problem_16_spec l count ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_partial_solve_wit_1_pure := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p016_count_distinct_characters_partial_solve_wit_1_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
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
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_partial_solve_wit_1 := p016_count_distinct_characters_partial_solve_wit_1_pure -> p016_count_distinct_characters_partial_solve_wit_1_aux.

Definition p016_count_distinct_characters_partial_solve_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((str_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_partial_solve_wit_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (seen: Z) (c: Z) (count: Z) (j: Z) (i: Z) ,
  “ (j < i) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (j < i) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_16_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_distinct_lower_upto (i) (l))) ” 
  &&  “ (c = (lower ((Znth (i) (l) (0))))) ” 
  &&  “ (lower_seen_state j i l c seen ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((str_pre + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre j 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p016_count_distinct_characters_safety_wit_1 : p016_count_distinct_characters_safety_wit_1.
Axiom proof_of_p016_count_distinct_characters_safety_wit_2 : p016_count_distinct_characters_safety_wit_2.
Axiom proof_of_p016_count_distinct_characters_safety_wit_3 : p016_count_distinct_characters_safety_wit_3.
Axiom proof_of_p016_count_distinct_characters_safety_wit_4 : p016_count_distinct_characters_safety_wit_4.
Axiom proof_of_p016_count_distinct_characters_safety_wit_5 : p016_count_distinct_characters_safety_wit_5.
Axiom proof_of_p016_count_distinct_characters_safety_wit_6 : p016_count_distinct_characters_safety_wit_6.
Axiom proof_of_p016_count_distinct_characters_safety_wit_7 : p016_count_distinct_characters_safety_wit_7.
Axiom proof_of_p016_count_distinct_characters_safety_wit_8 : p016_count_distinct_characters_safety_wit_8.
Axiom proof_of_p016_count_distinct_characters_safety_wit_9 : p016_count_distinct_characters_safety_wit_9.
Axiom proof_of_p016_count_distinct_characters_safety_wit_10 : p016_count_distinct_characters_safety_wit_10.
Axiom proof_of_p016_count_distinct_characters_safety_wit_11 : p016_count_distinct_characters_safety_wit_11.
Axiom proof_of_p016_count_distinct_characters_safety_wit_12 : p016_count_distinct_characters_safety_wit_12.
Axiom proof_of_p016_count_distinct_characters_safety_wit_13 : p016_count_distinct_characters_safety_wit_13.
Axiom proof_of_p016_count_distinct_characters_safety_wit_14 : p016_count_distinct_characters_safety_wit_14.
Axiom proof_of_p016_count_distinct_characters_safety_wit_15 : p016_count_distinct_characters_safety_wit_15.
Axiom proof_of_p016_count_distinct_characters_safety_wit_16 : p016_count_distinct_characters_safety_wit_16.
Axiom proof_of_p016_count_distinct_characters_safety_wit_17 : p016_count_distinct_characters_safety_wit_17.
Axiom proof_of_p016_count_distinct_characters_safety_wit_18 : p016_count_distinct_characters_safety_wit_18.
Axiom proof_of_p016_count_distinct_characters_entail_wit_1 : p016_count_distinct_characters_entail_wit_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_2 : p016_count_distinct_characters_entail_wit_2.
Axiom proof_of_p016_count_distinct_characters_entail_wit_3_1 : p016_count_distinct_characters_entail_wit_3_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_3_2 : p016_count_distinct_characters_entail_wit_3_2.
Axiom proof_of_p016_count_distinct_characters_entail_wit_3_3 : p016_count_distinct_characters_entail_wit_3_3.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4 : p016_count_distinct_characters_entail_wit_4.
Axiom proof_of_p016_count_distinct_characters_entail_wit_5 : p016_count_distinct_characters_entail_wit_5.
Axiom proof_of_p016_count_distinct_characters_entail_wit_6 : p016_count_distinct_characters_entail_wit_6.
Axiom proof_of_p016_count_distinct_characters_entail_wit_7_1 : p016_count_distinct_characters_entail_wit_7_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_7_2 : p016_count_distinct_characters_entail_wit_7_2.
Axiom proof_of_p016_count_distinct_characters_entail_wit_7_3 : p016_count_distinct_characters_entail_wit_7_3.
Axiom proof_of_p016_count_distinct_characters_entail_wit_8_1 : p016_count_distinct_characters_entail_wit_8_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_8_2 : p016_count_distinct_characters_entail_wit_8_2.
Axiom proof_of_p016_count_distinct_characters_entail_wit_9 : p016_count_distinct_characters_entail_wit_9.
Axiom proof_of_p016_count_distinct_characters_entail_wit_10 : p016_count_distinct_characters_entail_wit_10.
Axiom proof_of_p016_count_distinct_characters_entail_wit_11 : p016_count_distinct_characters_entail_wit_11.
Axiom proof_of_p016_count_distinct_characters_entail_wit_12_1 : p016_count_distinct_characters_entail_wit_12_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_12_2 : p016_count_distinct_characters_entail_wit_12_2.
Axiom proof_of_p016_count_distinct_characters_entail_wit_13 : p016_count_distinct_characters_entail_wit_13.
Axiom proof_of_p016_count_distinct_characters_entail_wit_14 : p016_count_distinct_characters_entail_wit_14.
Axiom proof_of_p016_count_distinct_characters_return_wit_1 : p016_count_distinct_characters_return_wit_1.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_1_pure : p016_count_distinct_characters_partial_solve_wit_1_pure.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_1 : p016_count_distinct_characters_partial_solve_wit_1.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_2 : p016_count_distinct_characters_partial_solve_wit_2.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_3 : p016_count_distinct_characters_partial_solve_wit_3.

End VC_Correct.
