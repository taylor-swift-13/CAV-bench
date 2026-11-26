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
Require Import p018_how_many_times.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p018_how_many_times -----*)

Definition p018_how_many_times_safety_wit_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_2 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_3 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_4 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_5 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_6 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval = 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_7 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_8 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_9 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 > retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_10 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <= retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_11 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((n0 - m0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n0 - m0 )) ”
.

Definition p018_how_many_times_safety_wit_12 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((n0 - m0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n0 - m0 )) ”
.

Definition p018_how_many_times_safety_wit_13 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((n0 - m0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n0 - m0 )) ”
.

Definition p018_how_many_times_safety_wit_14 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((n0 - m0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n0 - m0 )) ”
.

Definition p018_how_many_times_safety_wit_15 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_16 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_17 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_18 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_19 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_20 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_21 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_22 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_23 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((i0 + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i0 + j )) ”
.

Definition p018_how_many_times_safety_wit_24 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((i0 + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i0 + j )) ”
.

Definition p018_how_many_times_safety_wit_25 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_26 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_27 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p018_how_many_times_safety_wit_28 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p018_how_many_times_safety_wit_29 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p018_how_many_times_safety_wit_30 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p018_how_many_times_safety_wit_31 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_32 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_33 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (ok <> 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p018_how_many_times_safety_wit_34 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (ok = 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p018_how_many_times_safety_wit_35 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (ok = 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((out0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out0 + 1 )) ”
.

Definition p018_how_many_times_safety_wit_36 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (ok = 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_37 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (ok <> 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> out0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((i0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i0 + 1 )) ”
.

Definition p018_how_many_times_safety_wit_38 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (ok = 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i0)
  **  ((( &( "out" ) )) # Int  |-> (out0 + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "substring" ) )) # Ptr  |-> substring)
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((i0 + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i0 + 1 )) ”
.

Definition p018_how_many_times_entail_wit_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <= retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (l) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= ((retval - retval_2 ) + 1 )) ” 
  &&  “ (0 = (count_matches_upto (0) (l) (sub))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = retval_2) ” 
  &&  “ (retval >= retval_2) ” 
  &&  “ (retval_2 > 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < retval_2)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (retval_2 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= ((retval - retval_2 ) + 1 )) ” 
  &&  “ (0 = (count_matches_upto (0) (l) (sub))) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (retval >= retval_2) ” 
  &&  “ (retval_2 > 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < retval_2)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (retval_2 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= ((retval - retval_2 ) + 1 )) ” 
  &&  “ (0 = (count_matches_upto (0) (l) (sub))) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 = retval_2) ” 
  &&  “ (retval >= retval_2) ” 
  &&  “ (retval_2 > 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < retval_2)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (retval_2 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= ((retval - retval_2 ) + 1 )) ” 
  &&  “ (0 = (count_matches_upto (0) (l) (sub))) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ (retval >= retval_2) ” 
  &&  “ (retval_2 > 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval_2) ” 
  &&  “ (retval_2 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < retval_2)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (retval_2 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_2_1 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (match_progress i 0 1 l sub ) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i + m0 ) <= n0) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (match_progress i 0 1 l sub ) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i + m0 ) <= n0) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_2_2 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (match_progress i 0 1 l sub ) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i + m0 ) <= n0) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (match_progress i 0 1 l sub ) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i + m0 ) <= n0) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_2_3 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (match_progress i 0 1 l sub ) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i + m0 ) <= n0) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (match_progress i 0 1 l sub ) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i + m0 ) <= n0) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_2_4 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (1 = 0) ” 
  &&  “ (match_progress i 0 1 l sub ) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i + m0 ) <= n0) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (match_progress i 0 1 l sub ) ” 
  &&  “ (0 <= i) ” 
  &&  “ ((i + m0 ) <= n0) ” 
  &&  “ (0 <= (i + 0 )) ” 
  &&  “ ((i + 0 ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_3_1 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (match_progress i0 (j + 1 ) 0 l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + (j + 1 ) )) ” 
  &&  “ ((i0 + (j + 1 ) ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m0) ” 
  &&  “ (0 = 1) ” 
  &&  “ (match_progress i0 (j + 1 ) 0 l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + (j + 1 ) )) ” 
  &&  “ ((i0 + (j + 1 ) ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_3_2 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (match_progress i0 (j + 1 ) 0 l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + (j + 1 ) )) ” 
  &&  “ ((i0 + (j + 1 ) ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m0) ” 
  &&  “ (0 = 1) ” 
  &&  “ (match_progress i0 (j + 1 ) 0 l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + (j + 1 ) )) ” 
  &&  “ ((i0 + (j + 1 ) ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_3_3 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 (j + 1 ) ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + (j + 1 ) )) ” 
  &&  “ ((i0 + (j + 1 ) ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 (j + 1 ) ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + (j + 1 ) )) ” 
  &&  “ ((i0 + (j + 1 ) ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_3_4 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (i0: Z) ,
  “ ((Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (sub) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 (j + 1 ) ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + (j + 1 ) )) ” 
  &&  “ ((i0 + (j + 1 ) ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 (j + 1 ) ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + (j + 1 ) )) ” 
  &&  “ ((i0 + (j + 1 ) ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_4_1 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (ok = 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i0 + 1 )) ” 
  &&  “ ((i0 + 1 ) <= ((n0 - m0 ) + 1 )) ” 
  &&  “ ((out0 + 1 ) = (count_matches_upto ((i0 + 1 )) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i0 + 1 )) ” 
  &&  “ ((i0 + 1 ) <= ((n0 - m0 ) + 1 )) ” 
  &&  “ ((out0 + 1 ) = (count_matches_upto ((i0 + 1 )) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i0 + 1 )) ” 
  &&  “ ((i0 + 1 ) <= ((n0 - m0 ) + 1 )) ” 
  &&  “ ((out0 + 1 ) = (count_matches_upto ((i0 + 1 )) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i0 + 1 )) ” 
  &&  “ ((i0 + 1 ) <= ((n0 - m0 ) + 1 )) ” 
  &&  “ ((out0 + 1 ) = (count_matches_upto ((i0 + 1 )) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_4_2 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (out0: Z) (i0: Z) ,
  “ (ok <> 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i0 + 1 )) ” 
  &&  “ ((i0 + 1 ) <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out0 = (count_matches_upto ((i0 + 1 )) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i0 + 1 )) ” 
  &&  “ ((i0 + 1 ) <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out0 = (count_matches_upto ((i0 + 1 )) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i0 + 1 )) ” 
  &&  “ ((i0 + 1 ) <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out0 = (count_matches_upto ((i0 + 1 )) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i0 + 1 )) ” 
  &&  “ ((i0 + 1 ) <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out0 = (count_matches_upto ((i0 + 1 )) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_return_wit_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i > (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ” 
  &&  “ (problem_18_spec l sub out ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_2 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i > (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ” 
  &&  “ (problem_18_spec l sub out ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_3 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i > (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = m0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ” 
  &&  “ (problem_18_spec l sub out ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_4 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (substring: Z) (str: Z) (j: Z) (ok: Z) (out: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (i > (n0 - m0 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n0 - m0 ) + 1 )) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (j = 0) ” 
  &&  “ (n0 >= m0) ” 
  &&  “ (m0 > 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n0)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m0)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ” 
  &&  “ (problem_18_spec l sub out ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_5 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 > retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (l) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ” 
  &&  “ (problem_18_spec l sub 0 ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_6 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (l) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ” 
  &&  “ (problem_18_spec l sub 0 ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_7 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval = 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (l) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub) (0)) <> 0)) ” 
  &&  “ (problem_18_spec l sub 0 ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_1_pure := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  ((( &( "n0" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p018_how_many_times_partial_solve_wit_1_aux := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_1 := p018_how_many_times_partial_solve_wit_1_pure -> p018_how_many_times_partial_solve_wit_1_aux.

Definition p018_how_many_times_partial_solve_wit_2_pure := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  ((( &( "m0" ) )) # Int  |->_)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub) (0)) <> 0)) ”
.

Definition p018_how_many_times_partial_solve_wit_2_aux := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (sub: (@list Z)) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ ((Zlength (sub)) = m) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (sub) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_2 := p018_how_many_times_partial_solve_wit_2_pure -> p018_how_many_times_partial_solve_wit_2_aux.

Definition p018_how_many_times_partial_solve_wit_3 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (i0: Z) ,
  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (((str + ((i0 + j ) * sizeof(CHAR) ) )) # Char  |-> (Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str (i0 + j ) 0 (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_4 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (i0: Z) ,
  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (((str + ((i0 + j ) * sizeof(CHAR) ) )) # Char  |-> (Znth (i0 + j ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str (i0 + j ) 0 (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_5 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (i0: Z) ,
  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (((substring + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (sub) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i substring j 0 (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_6 := 
forall (sub: (@list Z)) (l: (@list Z)) (substring: Z) (str: Z) (n0: Z) (ok: Z) (m0: Z) (j: Z) (i0: Z) ,
  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (m0 + 1 )) ” 
  &&  “ (j < m0) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (ok = 0) ” 
  &&  “ (match_progress i0 j ok l sub ) ” 
  &&  “ (0 <= i0) ” 
  &&  “ ((i0 + m0 ) <= n0) ” 
  &&  “ (0 <= (i0 + j )) ” 
  &&  “ ((i0 + j ) < (n0 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ”
  &&  (((substring + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (sub) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i substring j 0 (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
  **  (CharArray.full str (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p018_how_many_times_safety_wit_1 : p018_how_many_times_safety_wit_1.
Axiom proof_of_p018_how_many_times_safety_wit_2 : p018_how_many_times_safety_wit_2.
Axiom proof_of_p018_how_many_times_safety_wit_3 : p018_how_many_times_safety_wit_3.
Axiom proof_of_p018_how_many_times_safety_wit_4 : p018_how_many_times_safety_wit_4.
Axiom proof_of_p018_how_many_times_safety_wit_5 : p018_how_many_times_safety_wit_5.
Axiom proof_of_p018_how_many_times_safety_wit_6 : p018_how_many_times_safety_wit_6.
Axiom proof_of_p018_how_many_times_safety_wit_7 : p018_how_many_times_safety_wit_7.
Axiom proof_of_p018_how_many_times_safety_wit_8 : p018_how_many_times_safety_wit_8.
Axiom proof_of_p018_how_many_times_safety_wit_9 : p018_how_many_times_safety_wit_9.
Axiom proof_of_p018_how_many_times_safety_wit_10 : p018_how_many_times_safety_wit_10.
Axiom proof_of_p018_how_many_times_safety_wit_11 : p018_how_many_times_safety_wit_11.
Axiom proof_of_p018_how_many_times_safety_wit_12 : p018_how_many_times_safety_wit_12.
Axiom proof_of_p018_how_many_times_safety_wit_13 : p018_how_many_times_safety_wit_13.
Axiom proof_of_p018_how_many_times_safety_wit_14 : p018_how_many_times_safety_wit_14.
Axiom proof_of_p018_how_many_times_safety_wit_15 : p018_how_many_times_safety_wit_15.
Axiom proof_of_p018_how_many_times_safety_wit_16 : p018_how_many_times_safety_wit_16.
Axiom proof_of_p018_how_many_times_safety_wit_17 : p018_how_many_times_safety_wit_17.
Axiom proof_of_p018_how_many_times_safety_wit_18 : p018_how_many_times_safety_wit_18.
Axiom proof_of_p018_how_many_times_safety_wit_19 : p018_how_many_times_safety_wit_19.
Axiom proof_of_p018_how_many_times_safety_wit_20 : p018_how_many_times_safety_wit_20.
Axiom proof_of_p018_how_many_times_safety_wit_21 : p018_how_many_times_safety_wit_21.
Axiom proof_of_p018_how_many_times_safety_wit_22 : p018_how_many_times_safety_wit_22.
Axiom proof_of_p018_how_many_times_safety_wit_23 : p018_how_many_times_safety_wit_23.
Axiom proof_of_p018_how_many_times_safety_wit_24 : p018_how_many_times_safety_wit_24.
Axiom proof_of_p018_how_many_times_safety_wit_25 : p018_how_many_times_safety_wit_25.
Axiom proof_of_p018_how_many_times_safety_wit_26 : p018_how_many_times_safety_wit_26.
Axiom proof_of_p018_how_many_times_safety_wit_27 : p018_how_many_times_safety_wit_27.
Axiom proof_of_p018_how_many_times_safety_wit_28 : p018_how_many_times_safety_wit_28.
Axiom proof_of_p018_how_many_times_safety_wit_29 : p018_how_many_times_safety_wit_29.
Axiom proof_of_p018_how_many_times_safety_wit_30 : p018_how_many_times_safety_wit_30.
Axiom proof_of_p018_how_many_times_safety_wit_31 : p018_how_many_times_safety_wit_31.
Axiom proof_of_p018_how_many_times_safety_wit_32 : p018_how_many_times_safety_wit_32.
Axiom proof_of_p018_how_many_times_safety_wit_33 : p018_how_many_times_safety_wit_33.
Axiom proof_of_p018_how_many_times_safety_wit_34 : p018_how_many_times_safety_wit_34.
Axiom proof_of_p018_how_many_times_safety_wit_35 : p018_how_many_times_safety_wit_35.
Axiom proof_of_p018_how_many_times_safety_wit_36 : p018_how_many_times_safety_wit_36.
Axiom proof_of_p018_how_many_times_safety_wit_37 : p018_how_many_times_safety_wit_37.
Axiom proof_of_p018_how_many_times_safety_wit_38 : p018_how_many_times_safety_wit_38.
Axiom proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Axiom proof_of_p018_how_many_times_entail_wit_2_1 : p018_how_many_times_entail_wit_2_1.
Axiom proof_of_p018_how_many_times_entail_wit_2_2 : p018_how_many_times_entail_wit_2_2.
Axiom proof_of_p018_how_many_times_entail_wit_2_3 : p018_how_many_times_entail_wit_2_3.
Axiom proof_of_p018_how_many_times_entail_wit_2_4 : p018_how_many_times_entail_wit_2_4.
Axiom proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Axiom proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Axiom proof_of_p018_how_many_times_entail_wit_3_3 : p018_how_many_times_entail_wit_3_3.
Axiom proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Axiom proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Axiom proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Axiom proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Axiom proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Axiom proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Axiom proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Axiom proof_of_p018_how_many_times_return_wit_5 : p018_how_many_times_return_wit_5.
Axiom proof_of_p018_how_many_times_return_wit_6 : p018_how_many_times_return_wit_6.
Axiom proof_of_p018_how_many_times_return_wit_7 : p018_how_many_times_return_wit_7.
Axiom proof_of_p018_how_many_times_partial_solve_wit_1_pure : p018_how_many_times_partial_solve_wit_1_pure.
Axiom proof_of_p018_how_many_times_partial_solve_wit_1 : p018_how_many_times_partial_solve_wit_1.
Axiom proof_of_p018_how_many_times_partial_solve_wit_2_pure : p018_how_many_times_partial_solve_wit_2_pure.
Axiom proof_of_p018_how_many_times_partial_solve_wit_2 : p018_how_many_times_partial_solve_wit_2.
Axiom proof_of_p018_how_many_times_partial_solve_wit_3 : p018_how_many_times_partial_solve_wit_3.
Axiom proof_of_p018_how_many_times_partial_solve_wit_4 : p018_how_many_times_partial_solve_wit_4.
Axiom proof_of_p018_how_many_times_partial_solve_wit_5 : p018_how_many_times_partial_solve_wit_5.
Axiom proof_of_p018_how_many_times_partial_solve_wit_6 : p018_how_many_times_partial_solve_wit_6.

End VC_Correct.
