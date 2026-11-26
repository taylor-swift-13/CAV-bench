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
Require Import p018_how_many_times.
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

(*----- Function p018_how_many_times -----*)

Definition p018_how_many_times_safety_wit_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_2 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_3 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_4 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_5 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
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
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval = 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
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
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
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
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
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
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 > retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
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
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <= retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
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
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n - m ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ ((n - m ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - m )) ”
.

Definition p018_how_many_times_safety_wit_12 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (i <= (n - m )) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n - m ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_13 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (i <= (n - m )) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n - m ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_14 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ ((i + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + j )) ”
.

Definition p018_how_many_times_safety_wit_15 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ ((i + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + j )) ”
.

Definition p018_how_many_times_safety_wit_16 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) <> (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_17 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) <> (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p018_how_many_times_safety_wit_18 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) = (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p018_how_many_times_safety_wit_19 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) = (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p018_how_many_times_safety_wit_20 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) <> (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p018_how_many_times_safety_wit_21 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) <> (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p018_how_many_times_safety_wit_22 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_23 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < m) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_24 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ (ok <> 1) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p018_how_many_times_safety_wit_25 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ (ok = 1) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < m) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p018_how_many_times_safety_wit_26 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ (ok = 1) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ ((out + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out + 1 )) ”
.

Definition p018_how_many_times_safety_wit_27 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ (ok = 1) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p018_how_many_times_safety_wit_28 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ (ok <> 1) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < m) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p018_how_many_times_safety_wit_29 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ (ok = 1) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Int  |-> (out + 1 ))
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p018_how_many_times_entail_wit_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <= retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
|--
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ((n - m ) + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + (count_matches_on_suffixes ((sublist (0) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_entail_wit_2 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (i <= (n - m )) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n - m ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  (“ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (1 = 0) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < 0) ” 
  &&  “ ((Znth ((i + k_2 )) (str0) (0)) <> (Znth (k_2) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_3_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) <> (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
|--
  (“ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (0 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((Znth ((i + k_2 )) (str0) (0)) <> (Znth (k_2) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_3_2 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k_3: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) <> (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((Znth ((i + k_3 )) (str0) (0)) <> (Znth (k_3) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
|--
  (“ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (0 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((Znth ((i + k_2 )) (str0) (0)) <> (Znth (k_2) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_3_3 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k_3: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) = (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((Znth ((i + k_3 )) (str0) (0)) <> (Znth (k_3) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
|--
  (“ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((Znth ((i + k_2 )) (str0) (0)) <> (Znth (k_2) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_3_4 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ ((Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0) = (Znth j (app (sub0) ((cons (0) (nil)))) 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
|--
  (“ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((Znth ((i + k_2 )) (str0) (0)) <> (Znth (k_2) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_4_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (j >= m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < j)) -> ((Znth ((i + k_3 )) (str0) (0)) = (Znth (k_3) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  (“ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < m) ” 
  &&  “ ((Znth ((i + k_2 )) (str0) (0)) <> (Znth (k_2) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_4_2 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k_3: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (j >= m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((Znth ((i + k_3 )) (str0) (0)) <> (Znth (k_3) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  (“ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < m) ” 
  &&  “ ((Znth ((i + k_2 )) (str0) (0)) <> (Znth (k_2) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) ))
.

Definition p018_how_many_times_entail_wit_5_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ (ok = 1) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((n - m ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= (out + 1 )) ” 
  &&  “ ((out + 1 ) <= (i + 1 )) ” 
  &&  “ (((out + 1 ) + (count_matches_on_suffixes ((sublist ((i + 1 )) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_entail_wit_5_2 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (i: Z) (j: Z) (out: Z) (ok: Z) ,
  “ (ok <> 1) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < m) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((n - m ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= (i + 1 )) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist ((i + 1 )) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_1 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (i > (n - m )) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= ((n - m ) + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (problem_18_spec str0 sub0 out ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_2 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 > retval) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
|--
  “ (problem_18_spec str0 sub0 0 ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_3 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
|--
  “ (problem_18_spec str0 sub0 0 ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_return_wit_4 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval = 0) ” 
  &&  “ (retval_2 = m) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
|--
  “ (problem_18_spec str0 sub0 0 ) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_1_pure := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub0) (0)) <> 0)) ”
  &&  ((( &( "n0" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ”
.

Definition p018_how_many_times_partial_solve_wit_1_aux := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (str0) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_1 := p018_how_many_times_partial_solve_wit_1_pure -> p018_how_many_times_partial_solve_wit_1_aux.

Definition p018_how_many_times_partial_solve_wit_2_pure := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub0) (0)) <> 0)) ”
  &&  ((( &( "m0" ) )) # Int  |->_)
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "ok" ) )) # Int  |-> 0)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub0) (0)) <> 0)) ”
.

Definition p018_how_many_times_partial_solve_wit_2_aux := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (sub0) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (str0) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (sub0) (0)) <> 0)) ”
  &&  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_2 := p018_how_many_times_partial_solve_wit_2_pure -> p018_how_many_times_partial_solve_wit_2_aux.

Definition p018_how_many_times_partial_solve_wit_3 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (((str_pre + ((i + j ) * sizeof(CHAR) ) )) # Char  |-> (Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre (i + j ) 0 (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_4 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (((str_pre + ((i + j ) * sizeof(CHAR) ) )) # Char  |-> (Znth (i + j ) (app (str0) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre (i + j ) 0 (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_5 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (k: Z) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((Znth ((i + k )) (str0) (0)) <> (Znth (k) (sub0) (0))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (((substring_pre + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (sub0) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i substring_pre j 0 (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
.

Definition p018_how_many_times_partial_solve_wit_6 := 
forall (substring_pre: Z) (str_pre: Z) (m: Z) (n: Z) (sub0: (@list Z)) (str0: (@list Z)) (out: Z) (ok: Z) (j: Z) (i: Z) ,
  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (j < m) ” 
  &&  “ ((Zlength (str0)) = n) ” 
  &&  “ ((Zlength (sub0)) = m) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n - m )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m) ” 
  &&  “ (0 <= ok) ” 
  &&  “ (ok <= 1) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (ok = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((Znth ((i + k )) (str0) (0)) = (Znth (k) (sub0) (0)))) ” 
  &&  “ ((out + (count_matches_on_suffixes ((sublist (i) (n) (str0))) (sub0)) ) = (count_matches_on_suffixes (str0) (sub0))) ”
  &&  (((substring_pre + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (sub0) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i substring_pre j 0 (m + 1 ) (app (sub0) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (str0) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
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
Axiom proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Axiom proof_of_p018_how_many_times_entail_wit_2 : p018_how_many_times_entail_wit_2.
Axiom proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Axiom proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Axiom proof_of_p018_how_many_times_entail_wit_3_3 : p018_how_many_times_entail_wit_3_3.
Axiom proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Axiom proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Axiom proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Axiom proof_of_p018_how_many_times_entail_wit_5_1 : p018_how_many_times_entail_wit_5_1.
Axiom proof_of_p018_how_many_times_entail_wit_5_2 : p018_how_many_times_entail_wit_5_2.
Axiom proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Axiom proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Axiom proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Axiom proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Axiom proof_of_p018_how_many_times_partial_solve_wit_1_pure : p018_how_many_times_partial_solve_wit_1_pure.
Axiom proof_of_p018_how_many_times_partial_solve_wit_1 : p018_how_many_times_partial_solve_wit_1.
Axiom proof_of_p018_how_many_times_partial_solve_wit_2_pure : p018_how_many_times_partial_solve_wit_2_pure.
Axiom proof_of_p018_how_many_times_partial_solve_wit_2 : p018_how_many_times_partial_solve_wit_2.
Axiom proof_of_p018_how_many_times_partial_solve_wit_3 : p018_how_many_times_partial_solve_wit_3.
Axiom proof_of_p018_how_many_times_partial_solve_wit_4 : p018_how_many_times_partial_solve_wit_4.
Axiom proof_of_p018_how_many_times_partial_solve_wit_5 : p018_how_many_times_partial_solve_wit_5.
Axiom proof_of_p018_how_many_times_partial_solve_wit_6 : p018_how_many_times_partial_solve_wit_6.

End VC_Correct.
