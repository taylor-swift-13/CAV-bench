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
Require Import p161_solve.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p161_solve -----*)

Definition p161_solve_safety_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "has_letter" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p161_solve_safety_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p161_solve_safety_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p161_solve_safety_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ False ”
.

Definition p161_solve_safety_wit_10 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p161_solve_safety_wit_11 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_12 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_13 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_14 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_15 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_16 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> 1)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_17 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> 1)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_18 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_19 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (has_letter = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_20 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p161_solve_safety_wit_21 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p161_solve_safety_wit_22 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 )) ”
.

Definition p161_solve_safety_wit_23 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p161_solve_safety_wit_24 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_25 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_26 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p161_solve_safety_wit_27 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p161_solve_safety_wit_28 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 )) ”
.

Definition p161_solve_safety_wit_29 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p161_solve_safety_wit_30 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_31 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_32 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_33 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_34 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_35 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (has_letter <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_36 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((len - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len - 1 ) - i )) ”
.

Definition p161_solve_safety_wit_37 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((len - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len - 1 )) ”
.

Definition p161_solve_safety_wit_38 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_39 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((rev (l))))) ((cons ((Znth ((len - 1 ) - i ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_40 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_41 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_entail_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 = (contains_letter_prefix (0) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full retval (len + 1 ) )
.

Definition p161_solve_entail_wit_2_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (1 = (contains_letter_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
.

Definition p161_solve_entail_wit_2_2 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (1 = (contains_letter_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
.

Definition p161_solve_entail_wit_2_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
.

Definition p161_solve_entail_wit_2_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
.

Definition p161_solve_entail_wit_2_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
.

Definition p161_solve_entail_wit_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (has_letter = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out 0 (sublist (0) (0) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out 0 (len + 1 ) )
.

Definition p161_solve_entail_wit_4_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p161_solve_entail_wit_4_2 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p161_solve_entail_wit_4_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p161_solve_entail_wit_4_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p161_solve_entail_wit_4_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p161_solve_entail_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (has_letter <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out 0 (sublist (0) (0) ((rev (l)))) )
  **  (CharArray.undef_seg out 0 (len + 1 ) )
.

Definition p161_solve_entail_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((rev (l))))) ((cons ((Znth ((len - 1 ) - i ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) ((rev (l)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p161_solve_return_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((rev (l))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (len + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_161_spec l out_l ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p161_solve_return_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((map (flip_char) (l))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (len + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_161_spec l out_l ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p161_solve_partial_solve_wit_1_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p161_solve_partial_solve_wit_1_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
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
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p161_solve_partial_solve_wit_1 := p161_solve_partial_solve_wit_1_pure -> p161_solve_partial_solve_wit_1_aux.

Definition p161_solve_partial_solve_wit_2_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p161_solve_partial_solve_wit_2_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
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
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p161_solve_partial_solve_wit_2 := p161_solve_partial_solve_wit_2_pure -> p161_solve_partial_solve_wit_2_aux.

Definition p161_solve_partial_solve_wit_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((s + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len + 1 ) )
.

Definition p161_solve_partial_solve_wit_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((s + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition p161_solve_partial_solve_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
.

Definition p161_solve_partial_solve_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
.

Definition p161_solve_partial_solve_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
.

Definition p161_solve_partial_solve_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
.

Definition p161_solve_partial_solve_wit_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
.

Definition p161_solve_partial_solve_wit_10 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((s + (((len - 1 ) - i ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((len - 1 ) - i ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s ((len - 1 ) - i ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition p161_solve_partial_solve_wit_11 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
.

Definition p161_solve_partial_solve_wit_12 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((rev (l)))) )
.

Definition p161_solve_partial_solve_wit_13 := 
forall (len: Z) (l: (@list Z)) (out: Z) (s: Z) (has_letter: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((map (flip_char) (l)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p161_solve_safety_wit_1 : p161_solve_safety_wit_1.
Axiom proof_of_p161_solve_safety_wit_2 : p161_solve_safety_wit_2.
Axiom proof_of_p161_solve_safety_wit_3 : p161_solve_safety_wit_3.
Axiom proof_of_p161_solve_safety_wit_4 : p161_solve_safety_wit_4.
Axiom proof_of_p161_solve_safety_wit_5 : p161_solve_safety_wit_5.
Axiom proof_of_p161_solve_safety_wit_6 : p161_solve_safety_wit_6.
Axiom proof_of_p161_solve_safety_wit_7 : p161_solve_safety_wit_7.
Axiom proof_of_p161_solve_safety_wit_8 : p161_solve_safety_wit_8.
Axiom proof_of_p161_solve_safety_wit_9 : p161_solve_safety_wit_9.
Axiom proof_of_p161_solve_safety_wit_10 : p161_solve_safety_wit_10.
Axiom proof_of_p161_solve_safety_wit_11 : p161_solve_safety_wit_11.
Axiom proof_of_p161_solve_safety_wit_12 : p161_solve_safety_wit_12.
Axiom proof_of_p161_solve_safety_wit_13 : p161_solve_safety_wit_13.
Axiom proof_of_p161_solve_safety_wit_14 : p161_solve_safety_wit_14.
Axiom proof_of_p161_solve_safety_wit_15 : p161_solve_safety_wit_15.
Axiom proof_of_p161_solve_safety_wit_16 : p161_solve_safety_wit_16.
Axiom proof_of_p161_solve_safety_wit_17 : p161_solve_safety_wit_17.
Axiom proof_of_p161_solve_safety_wit_18 : p161_solve_safety_wit_18.
Axiom proof_of_p161_solve_safety_wit_19 : p161_solve_safety_wit_19.
Axiom proof_of_p161_solve_safety_wit_20 : p161_solve_safety_wit_20.
Axiom proof_of_p161_solve_safety_wit_21 : p161_solve_safety_wit_21.
Axiom proof_of_p161_solve_safety_wit_22 : p161_solve_safety_wit_22.
Axiom proof_of_p161_solve_safety_wit_23 : p161_solve_safety_wit_23.
Axiom proof_of_p161_solve_safety_wit_24 : p161_solve_safety_wit_24.
Axiom proof_of_p161_solve_safety_wit_25 : p161_solve_safety_wit_25.
Axiom proof_of_p161_solve_safety_wit_26 : p161_solve_safety_wit_26.
Axiom proof_of_p161_solve_safety_wit_27 : p161_solve_safety_wit_27.
Axiom proof_of_p161_solve_safety_wit_28 : p161_solve_safety_wit_28.
Axiom proof_of_p161_solve_safety_wit_29 : p161_solve_safety_wit_29.
Axiom proof_of_p161_solve_safety_wit_30 : p161_solve_safety_wit_30.
Axiom proof_of_p161_solve_safety_wit_31 : p161_solve_safety_wit_31.
Axiom proof_of_p161_solve_safety_wit_32 : p161_solve_safety_wit_32.
Axiom proof_of_p161_solve_safety_wit_33 : p161_solve_safety_wit_33.
Axiom proof_of_p161_solve_safety_wit_34 : p161_solve_safety_wit_34.
Axiom proof_of_p161_solve_safety_wit_35 : p161_solve_safety_wit_35.
Axiom proof_of_p161_solve_safety_wit_36 : p161_solve_safety_wit_36.
Axiom proof_of_p161_solve_safety_wit_37 : p161_solve_safety_wit_37.
Axiom proof_of_p161_solve_safety_wit_38 : p161_solve_safety_wit_38.
Axiom proof_of_p161_solve_safety_wit_39 : p161_solve_safety_wit_39.
Axiom proof_of_p161_solve_safety_wit_40 : p161_solve_safety_wit_40.
Axiom proof_of_p161_solve_safety_wit_41 : p161_solve_safety_wit_41.
Axiom proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Axiom proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Axiom proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Axiom proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Axiom proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Axiom proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Axiom proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Axiom proof_of_p161_solve_entail_wit_4_1 : p161_solve_entail_wit_4_1.
Axiom proof_of_p161_solve_entail_wit_4_2 : p161_solve_entail_wit_4_2.
Axiom proof_of_p161_solve_entail_wit_4_3 : p161_solve_entail_wit_4_3.
Axiom proof_of_p161_solve_entail_wit_4_4 : p161_solve_entail_wit_4_4.
Axiom proof_of_p161_solve_entail_wit_4_5 : p161_solve_entail_wit_4_5.
Axiom proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Axiom proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Axiom proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Axiom proof_of_p161_solve_return_wit_2 : p161_solve_return_wit_2.
Axiom proof_of_p161_solve_partial_solve_wit_1_pure : p161_solve_partial_solve_wit_1_pure.
Axiom proof_of_p161_solve_partial_solve_wit_1 : p161_solve_partial_solve_wit_1.
Axiom proof_of_p161_solve_partial_solve_wit_2_pure : p161_solve_partial_solve_wit_2_pure.
Axiom proof_of_p161_solve_partial_solve_wit_2 : p161_solve_partial_solve_wit_2.
Axiom proof_of_p161_solve_partial_solve_wit_3 : p161_solve_partial_solve_wit_3.
Axiom proof_of_p161_solve_partial_solve_wit_4 : p161_solve_partial_solve_wit_4.
Axiom proof_of_p161_solve_partial_solve_wit_5 : p161_solve_partial_solve_wit_5.
Axiom proof_of_p161_solve_partial_solve_wit_6 : p161_solve_partial_solve_wit_6.
Axiom proof_of_p161_solve_partial_solve_wit_7 : p161_solve_partial_solve_wit_7.
Axiom proof_of_p161_solve_partial_solve_wit_8 : p161_solve_partial_solve_wit_8.
Axiom proof_of_p161_solve_partial_solve_wit_9 : p161_solve_partial_solve_wit_9.
Axiom proof_of_p161_solve_partial_solve_wit_10 : p161_solve_partial_solve_wit_10.
Axiom proof_of_p161_solve_partial_solve_wit_11 : p161_solve_partial_solve_wit_11.
Axiom proof_of_p161_solve_partial_solve_wit_12 : p161_solve_partial_solve_wit_12.
Axiom proof_of_p161_solve_partial_solve_wit_13 : p161_solve_partial_solve_wit_13.

End VC_Correct.
