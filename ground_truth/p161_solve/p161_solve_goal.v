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
Require Import p161_solve.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p161_solve -----*)

Definition p161_solve_safety_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "has_letter" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p161_solve_safety_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p161_solve_safety_wit_6 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p161_solve_safety_wit_7 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_8 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ False ”
.

Definition p161_solve_safety_wit_10 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p161_solve_safety_wit_11 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_12 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_14 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_15 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_16 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_17 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_18 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_19 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : (has_letter = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_20 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 1)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p161_solve_safety_wit_21 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (has_letter = (contains_letter (l)))) (PreH8 : (has_letter = 1)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p161_solve_safety_wit_22 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (has_letter = (contains_letter (l)))) (PreH9 : (has_letter = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ”
.

Definition p161_solve_safety_wit_23 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (has_letter = (contains_letter (l)))) (PreH9 : (has_letter = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p161_solve_safety_wit_24 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (has_letter = (contains_letter (l)))) (PreH8 : (has_letter = 1)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_25 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (has_letter = (contains_letter (l)))) (PreH9 : (has_letter = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_26 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (has_letter = (contains_letter (l)))) (PreH9 : (has_letter = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p161_solve_safety_wit_27 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p161_solve_safety_wit_28 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (has_letter = (contains_letter (l)))) (PreH11 : (has_letter = 1)) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ”
.

Definition p161_solve_safety_wit_29 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (has_letter = (contains_letter (l)))) (PreH11 : (has_letter = 1)) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p161_solve_safety_wit_30 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_31 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (has_letter = (contains_letter (l)))) (PreH12 : (has_letter = 1)) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_32 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (has_letter = (contains_letter (l)))) (PreH11 : (has_letter = 1)) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_33 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_34 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (has_letter = (contains_letter (l)))) (PreH12 : (has_letter = 1)) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_35 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : (has_letter <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_36 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((len - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len - 1 ) - i )) ”
.

Definition p161_solve_safety_wit_37 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((len - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len - 1 )) ”
.

Definition p161_solve_safety_wit_38 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_39 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (has_letter = (contains_letter (l)))) (PreH8 : (has_letter = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((Znth ((len - 1 ) - i ) (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_40 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 1)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_41 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_entail_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 = (contains_letter_prefix (0) (l))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full retval (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ (0 = (contains_letter_prefix (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
).

Definition p161_solve_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ (0 = (contains_letter_prefix (0) (l))) ”
.

Definition p161_solve_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p161_solve_entail_wit_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  (CharArray.undef_full retval (len + 1 ) )
.

Definition p161_solve_entail_wit_2_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (1 = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  TT && emp 
|--
  “ (1 = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p161_solve_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (1 = (contains_letter_prefix ((i + 1 )) (l)))
.

Definition p161_solve_entail_wit_2_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (1 = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  TT && emp 
|--
  “ (1 = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p161_solve_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (1 = (contains_letter_prefix ((i + 1 )) (l)))
.

Definition p161_solve_entail_wit_2_3 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  TT && emp 
|--
  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p161_solve_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (has_letter = (contains_letter_prefix ((i + 1 )) (l)))
.

Definition p161_solve_entail_wit_2_4 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  TT && emp 
|--
  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p161_solve_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (has_letter = (contains_letter_prefix ((i + 1 )) (l)))
.

Definition p161_solve_entail_wit_2_5 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  TT && emp 
|--
  “ (has_letter = (contains_letter_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p161_solve_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (has_letter = (contains_letter_prefix ((i + 1 )) (l)))
.

Definition p161_solve_entail_wit_3 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : (has_letter = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) ((@nil Z)) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (1 = (contains_letter (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p161_solve_entail_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) ((@nil Z)) (0)) = (flip_char ((Znth (k_2) (l) (0))))))
.

Definition p161_solve_entail_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  ((Zlength ((@nil Z))) = 0)
.

Definition p161_solve_entail_wit_3_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (1 = (contains_letter (l)))
.

Definition p161_solve_entail_wit_3_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p161_solve_entail_wit_4_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p161_solve_entail_wit_4_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p161_solve_entail_wit_4_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (has_letter = (contains_letter (l)))) (PreH12 : (has_letter = 1)) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (has_letter = (contains_letter (l)))) (PreH12 : (has_letter = 1)) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p161_solve_entail_wit_4_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (has_letter = (contains_letter (l)))) (PreH12 : (has_letter = 1)) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p161_solve_entail_wit_4_3 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (has_letter = (contains_letter (l)))) (PreH11 : (has_letter = 1)) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (has_letter = (contains_letter (l)))) (PreH11 : (has_letter = 1)) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p161_solve_entail_wit_4_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (has_letter = (contains_letter (l)))) (PreH11 : (has_letter = 1)) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))))) = (i + 1 ))
.

Definition p161_solve_entail_wit_4_4 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p161_solve_entail_wit_4_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))))) = (i + 1 ))
.

Definition p161_solve_entail_wit_4_5 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (has_letter = (contains_letter (l)))) (PreH12 : (has_letter = 1)) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (has_letter = (contains_letter (l)))) (PreH12 : (has_letter = 1)) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p161_solve_entail_wit_4_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_161_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (has_letter = (contains_letter (l)))) (PreH12 : (has_letter = 1)) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))))) = (i + 1 ))
.

Definition p161_solve_entail_wit_5 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : (has_letter <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) ((@nil Z)) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p161_solve_entail_wit_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) ((@nil Z)) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))
.

Definition p161_solve_entail_wit_5_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  ((Zlength ((@nil Z))) = 0)
.

Definition p161_solve_entail_wit_5_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (has_letter = 0)
.

Definition p161_solve_entail_wit_5_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (has_letter = (contains_letter (l)))
.

Definition p161_solve_entail_wit_5_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (has_letter: Z) (i: Z) (PreH1 : (has_letter <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p161_solve_entail_wit_6 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (has_letter = (contains_letter (l)))) (PreH8 : (has_letter = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l_2)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((Znth ((len - 1 ) - i ) (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (has_letter = (contains_letter (l)))) (PreH8 : (has_letter = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l_2)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((Znth ((len - 1 ) - i ) (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p161_solve_entail_wit_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (has_letter = (contains_letter (l)))) (PreH8 : (has_letter = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l_2)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  ((Zlength ((app (out_l_2) ((cons ((Znth ((len - 1 ) - i ) (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))))) = (i + 1 ))
.

Definition p161_solve_return_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (has_letter = (contains_letter (l)))) (PreH8 : (has_letter = 1)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l_2)) = i)) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < i)) -> ((Znth (k_4) (out_l_2) (0)) = (flip_char ((Znth (k_4) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_161_spec l out_l ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH8 : (has_letter = (contains_letter (l)))) (PreH9 : (has_letter = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l_2)) = i)) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < i)) -> ((Znth (k_4) (out_l_2) (0)) = (flip_char ((Znth (k_4) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_161_spec l out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p161_solve_return_wit_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (has_letter = (contains_letter (l)))) (PreH8 : (has_letter = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l_2)) = i)) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < i)) -> ((Znth (k_4) (out_l_2) (0)) = (Znth (((len - 1 ) - k_4 )) (l) (0))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_161_spec l out_l ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH8 : (has_letter = (contains_letter (l)))) (PreH9 : (has_letter = 0)) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l_2)) = i)) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < i)) -> ((Znth (k_4) (out_l_2) (0)) = (Znth (((len - 1 ) - k_4 )) (l) (0))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_161_spec l out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p161_solve_partial_solve_wit_1_pure := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p161_solve_partial_solve_wit_1_pure_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p161_solve_partial_solve_wit_1_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_161_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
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
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p161_solve_partial_solve_wit_1 := p161_solve_partial_solve_wit_1_pure -> p161_solve_partial_solve_wit_1_aux.

Definition p161_solve_partial_solve_wit_2_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p161_solve_partial_solve_wit_2_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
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
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p161_solve_partial_solve_wit_2 := p161_solve_partial_solve_wit_2_pure -> p161_solve_partial_solve_wit_2_aux.

Definition p161_solve_partial_solve_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (has_letter: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (has_letter = (contains_letter_prefix (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (has_letter = (contains_letter_prefix (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_full out (len + 1 ) )
.

Definition p161_solve_partial_solve_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 1)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition p161_solve_partial_solve_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (has_letter = (contains_letter (l)))) (PreH9 : (has_letter = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p161_solve_partial_solve_wit_6 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (has_letter = (contains_letter (l)))) (PreH11 : (has_letter = 1)) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p161_solve_partial_solve_wit_7 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_161_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (has_letter = (contains_letter (l)))) (PreH10 : (has_letter = 1)) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p161_solve_partial_solve_wit_8 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_161_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (has_letter = (contains_letter (l)))) (PreH9 : (has_letter = 1)) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p161_solve_partial_solve_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_161_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (has_letter = (contains_letter (l)))) (PreH11 : (has_letter = 1)) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p161_solve_partial_solve_wit_10 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((s_pre + (((len - 1 ) - i ) * sizeof(CHAR)))) # Char  |-> (Znth ((len - 1 ) - i ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre ((len - 1 ) - i ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition p161_solve_partial_solve_wit_11 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p161_solve_partial_solve_wit_12 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 1)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (flip_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p161_solve_partial_solve_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (has_letter: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_161_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (has_letter = (contains_letter (l)))) (PreH7 : (has_letter = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_161_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (has_letter = (contains_letter (l))) ” 
  &&  “ (has_letter = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (Znth (((len - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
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
