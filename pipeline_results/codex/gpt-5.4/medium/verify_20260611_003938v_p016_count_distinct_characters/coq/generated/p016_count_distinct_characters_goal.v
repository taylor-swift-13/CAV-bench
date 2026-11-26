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
Require Import p016_count_distinct_characters.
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

(*----- Function p016_count_distinct_characters -----*)

Definition p016_count_distinct_characters_safety_wit_1 := 
forall (l: (@list Z)) (str: Z) (l_2: (@list Z)) (retval: Z) ,
  “ (retval = (Zlength (l_2))) ” 
  &&  “ (0 <= ((Zlength (l)) + 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "count" ) )) # Int  |->_)
  **  (CharArray.full str ((Zlength (l_2)) + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_2 := 
forall (l: (@list Z)) (str: Z) (l_2: (@list Z)) (retval: Z) ,
  “ (retval = (Zlength (l_2))) ” 
  &&  “ (0 <= ((Zlength (l)) + 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (CharArray.full str ((Zlength (l_2)) + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_3 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "seen" ) )) # Int  |->_)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_4 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p016_count_distinct_characters_safety_wit_5 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p016_count_distinct_characters_safety_wit_6 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 )) ”
.

Definition p016_count_distinct_characters_safety_wit_7 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p016_count_distinct_characters_safety_wit_8 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_9 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_10 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "seen" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_11 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p016_count_distinct_characters_safety_wit_12 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p016_count_distinct_characters_safety_wit_13 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p016_count_distinct_characters_safety_wit_14 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p016_count_distinct_characters_safety_wit_15 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 )) ”
.

Definition p016_count_distinct_characters_safety_wit_16 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p016_count_distinct_characters_safety_wit_17 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 )) ”
.

Definition p016_count_distinct_characters_safety_wit_18 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p016_count_distinct_characters_safety_wit_19 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> ((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_20 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> ((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_21 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_22 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_23 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_24 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "d" ) )) # Int  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_25 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_26 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_27 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_28 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_29 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_30 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_31 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_32 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_33 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_34 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_35 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_36 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> 1)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_37 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_38 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p016_count_distinct_characters_safety_wit_39 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (seen = 0) ” 
  &&  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p016_count_distinct_characters_safety_wit_40 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (seen <> 0) ” 
  &&  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p016_count_distinct_characters_safety_wit_41 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (seen = 0) ” 
  &&  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_42 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (seen = 0) ” 
  &&  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "seen" ) )) # Int  |-> seen)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p016_count_distinct_characters_safety_wit_43 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (seen <> 0) ” 
  &&  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p016_count_distinct_characters_safety_wit_44 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (seen = 0) ” 
  &&  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p016_count_distinct_characters_entail_wit_1 := 
forall (str_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_2 := 
forall (str_pre: Z) (l: (@list Z)) (str: Z) (l_2: (@list Z)) (retval: Z) ,
  “ (retval = (Zlength (l_2))) ” 
  &&  “ (0 <= ((Zlength (l)) + 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str ((Zlength (l_2)) + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (Zlength (l))) ” 
  &&  “ (0 = (count_distinct_case_insensitive ((sublist (0) (0) (l))))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_3_1 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < 0) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 )) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_3_2 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> (Znth i (app (l) ((cons (0) (nil)))) 0))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < 0) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = (Znth i (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_3_3 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> (Znth i (app (l) ((cons (0) (nil)))) 0))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (0 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < 0) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = (Znth i (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_1 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k_3: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((lowercase_char ((Znth (k_3) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_2 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_3 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k_3: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((lowercase_char ((Znth (k_3) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_4 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_5 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_6 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k_3: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) = c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((lowercase_char ((Znth (k_3) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_7 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k_3: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((lowercase_char ((Znth (k_3) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_8 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_9 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_10 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k_3: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((lowercase_char ((Znth (k_3) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_11 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_4_12 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k_3: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (((Znth j (app (l) ((cons (0) (nil)))) 0) + 32 ) <> c) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth j (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 < j) ” 
  &&  “ ((lowercase_char ((Znth (k_3) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (j + 1 ))) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (EX (k_2: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < (j + 1 )) ” 
  &&  “ ((lowercase_char ((Znth (k_2) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p016_count_distinct_characters_entail_wit_5_1 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (seen = 0) ” 
  &&  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ ((count + 1 ) = (count_distinct_case_insensitive ((sublist (0) ((i + 1 )) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_entail_wit_5_2 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (seen <> 0) ” 
  &&  “ (j >= i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) ((i + 1 )) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_return_wit_1 := 
forall (str_pre: Z) (n: Z) (l: (@list Z)) (count: Z) (n_2: Z) (i: Z) ,
  “ (i >= n_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_2) ” 
  &&  “ (n_2 = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n_2 + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (count = (count_distinct_case_insensitive (l))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_partial_solve_wit_1_pure := 
forall (l: (@list Z)) (str: Z) (l_2: (@list Z)) ,
  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (Zlength (l_2))) ” 
  &&  “ ((Zlength (l_2)) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = (Zlength (l_2))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l_2)))) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p016_count_distinct_characters_partial_solve_wit_1_aux := 
forall (l: (@list Z)) (str: Z) (l_2: (@list Z)) ,
  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (Zlength (l_2))) ” 
  &&  “ ((Zlength (l_2)) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = (Zlength (l_2))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l_2)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ((Zlength (l)) + 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str ((Zlength (l_2)) + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_partial_solve_wit_1 := p016_count_distinct_characters_partial_solve_wit_1_pure -> p016_count_distinct_characters_partial_solve_wit_1_aux.

Definition p016_count_distinct_characters_partial_solve_wit_2 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (((str_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_partial_solve_wit_3 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (k: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < j) ” 
  &&  “ ((lowercase_char ((Znth (k) (l) (0)))) = c) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (((str_pre + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre j 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p016_count_distinct_characters_partial_solve_wit_4 := 
forall (str_pre: Z) (l: (@list Z)) (count: Z) (seen: Z) (j: Z) (c: Z) (n: Z) (i: Z) ,
  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (j < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (c = (lowercase_char ((Znth (i) (l) (0))))) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ (seen = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < j)) -> ((lowercase_char ((Znth (k) (l) (0)))) <> c)) ” 
  &&  “ (count = (count_distinct_case_insensitive ((sublist (0) (i) (l))))) ”
  &&  (((str_pre + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre j 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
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
Axiom proof_of_p016_count_distinct_characters_safety_wit_19 : p016_count_distinct_characters_safety_wit_19.
Axiom proof_of_p016_count_distinct_characters_safety_wit_20 : p016_count_distinct_characters_safety_wit_20.
Axiom proof_of_p016_count_distinct_characters_safety_wit_21 : p016_count_distinct_characters_safety_wit_21.
Axiom proof_of_p016_count_distinct_characters_safety_wit_22 : p016_count_distinct_characters_safety_wit_22.
Axiom proof_of_p016_count_distinct_characters_safety_wit_23 : p016_count_distinct_characters_safety_wit_23.
Axiom proof_of_p016_count_distinct_characters_safety_wit_24 : p016_count_distinct_characters_safety_wit_24.
Axiom proof_of_p016_count_distinct_characters_safety_wit_25 : p016_count_distinct_characters_safety_wit_25.
Axiom proof_of_p016_count_distinct_characters_safety_wit_26 : p016_count_distinct_characters_safety_wit_26.
Axiom proof_of_p016_count_distinct_characters_safety_wit_27 : p016_count_distinct_characters_safety_wit_27.
Axiom proof_of_p016_count_distinct_characters_safety_wit_28 : p016_count_distinct_characters_safety_wit_28.
Axiom proof_of_p016_count_distinct_characters_safety_wit_29 : p016_count_distinct_characters_safety_wit_29.
Axiom proof_of_p016_count_distinct_characters_safety_wit_30 : p016_count_distinct_characters_safety_wit_30.
Axiom proof_of_p016_count_distinct_characters_safety_wit_31 : p016_count_distinct_characters_safety_wit_31.
Axiom proof_of_p016_count_distinct_characters_safety_wit_32 : p016_count_distinct_characters_safety_wit_32.
Axiom proof_of_p016_count_distinct_characters_safety_wit_33 : p016_count_distinct_characters_safety_wit_33.
Axiom proof_of_p016_count_distinct_characters_safety_wit_34 : p016_count_distinct_characters_safety_wit_34.
Axiom proof_of_p016_count_distinct_characters_safety_wit_35 : p016_count_distinct_characters_safety_wit_35.
Axiom proof_of_p016_count_distinct_characters_safety_wit_36 : p016_count_distinct_characters_safety_wit_36.
Axiom proof_of_p016_count_distinct_characters_safety_wit_37 : p016_count_distinct_characters_safety_wit_37.
Axiom proof_of_p016_count_distinct_characters_safety_wit_38 : p016_count_distinct_characters_safety_wit_38.
Axiom proof_of_p016_count_distinct_characters_safety_wit_39 : p016_count_distinct_characters_safety_wit_39.
Axiom proof_of_p016_count_distinct_characters_safety_wit_40 : p016_count_distinct_characters_safety_wit_40.
Axiom proof_of_p016_count_distinct_characters_safety_wit_41 : p016_count_distinct_characters_safety_wit_41.
Axiom proof_of_p016_count_distinct_characters_safety_wit_42 : p016_count_distinct_characters_safety_wit_42.
Axiom proof_of_p016_count_distinct_characters_safety_wit_43 : p016_count_distinct_characters_safety_wit_43.
Axiom proof_of_p016_count_distinct_characters_safety_wit_44 : p016_count_distinct_characters_safety_wit_44.
Axiom proof_of_p016_count_distinct_characters_entail_wit_1 : p016_count_distinct_characters_entail_wit_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_2 : p016_count_distinct_characters_entail_wit_2.
Axiom proof_of_p016_count_distinct_characters_entail_wit_3_1 : p016_count_distinct_characters_entail_wit_3_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_3_2 : p016_count_distinct_characters_entail_wit_3_2.
Axiom proof_of_p016_count_distinct_characters_entail_wit_3_3 : p016_count_distinct_characters_entail_wit_3_3.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_1 : p016_count_distinct_characters_entail_wit_4_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_2 : p016_count_distinct_characters_entail_wit_4_2.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_3 : p016_count_distinct_characters_entail_wit_4_3.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_4 : p016_count_distinct_characters_entail_wit_4_4.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_5 : p016_count_distinct_characters_entail_wit_4_5.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_6 : p016_count_distinct_characters_entail_wit_4_6.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_7 : p016_count_distinct_characters_entail_wit_4_7.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_8 : p016_count_distinct_characters_entail_wit_4_8.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_9 : p016_count_distinct_characters_entail_wit_4_9.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_10 : p016_count_distinct_characters_entail_wit_4_10.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_11 : p016_count_distinct_characters_entail_wit_4_11.
Axiom proof_of_p016_count_distinct_characters_entail_wit_4_12 : p016_count_distinct_characters_entail_wit_4_12.
Axiom proof_of_p016_count_distinct_characters_entail_wit_5_1 : p016_count_distinct_characters_entail_wit_5_1.
Axiom proof_of_p016_count_distinct_characters_entail_wit_5_2 : p016_count_distinct_characters_entail_wit_5_2.
Axiom proof_of_p016_count_distinct_characters_return_wit_1 : p016_count_distinct_characters_return_wit_1.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_1_pure : p016_count_distinct_characters_partial_solve_wit_1_pure.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_1 : p016_count_distinct_characters_partial_solve_wit_1.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_2 : p016_count_distinct_characters_partial_solve_wit_2.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_3 : p016_count_distinct_characters_partial_solve_wit_3.
Axiom proof_of_p016_count_distinct_characters_partial_solve_wit_4 : p016_count_distinct_characters_partial_solve_wit_4.

End VC_Correct.
