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
Require Import p080_is_happy.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p080_is_happy -----*)

Definition p080_is_happy_safety_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p080_is_happy_safety_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p080_is_happy_safety_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p080_is_happy_safety_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p080_is_happy_safety_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p080_is_happy_safety_wit_6 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p080_is_happy_safety_wit_7 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p080_is_happy_safety_wit_8 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p080_is_happy_safety_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p080_is_happy_safety_wit_10 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i - 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 2 )) ”
.

Definition p080_is_happy_safety_wit_11 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p080_is_happy_safety_wit_12 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p080_is_happy_safety_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p080_is_happy_safety_wit_14 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p080_is_happy_entail_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= len) ” 
  &&  “ (happy_prefix 2 l ) ” 
  &&  “ (happy_adjacent 2 l ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (happy_adjacent 2 l ) ” 
  &&  “ (happy_prefix 2 l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p080_is_happy_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (happy_adjacent 2 l )
.

Definition p080_is_happy_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (happy_prefix 2 l )
.

Definition p080_is_happy_entail_wit_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p080_is_happy_entail_wit_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (happy_prefix (i + 1 ) l ) ” 
  &&  “ (happy_adjacent (i + 1 ) l ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  TT && emp 
|--
  “ (happy_adjacent (i + 1 ) l ) ” 
  &&  “ (happy_prefix (i + 1 ) l ) ”
  &&  emp
).

Definition p080_is_happy_entail_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  (happy_adjacent (i + 1 ) l )
.

Definition p080_is_happy_entail_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  (happy_prefix (i + 1 ) l )
.

Definition p080_is_happy_return_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_80_spec l 1 ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  TT && emp 
|--
  “ (problem_80_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p080_is_happy_return_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  (problem_80_spec l 1 )
.

Definition p080_is_happy_return_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p080_is_happy_return_wit_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_80_spec l 0 ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  TT && emp 
|--
  “ (problem_80_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p080_is_happy_return_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  (problem_80_spec l 0 )
.

Definition p080_is_happy_return_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH3 : (i < len)) (PreH4 : (3 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (2 <= i)) (PreH11 : (i <= len)) (PreH12 : (happy_prefix i l )) (PreH13 : (happy_adjacent i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p080_is_happy_return_wit_3 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_80_spec l 0 ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  TT && emp 
|--
  “ (problem_80_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p080_is_happy_return_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  (problem_80_spec l 0 )
.

Definition p080_is_happy_return_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p080_is_happy_return_wit_4 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_80_spec l 0 ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_80_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p080_is_happy_return_wit_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_80_spec l 0 )
.

Definition p080_is_happy_return_wit_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (retval >= 3)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_80_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p080_is_happy_return_wit_5 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 3)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_80_spec l 0 ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 3)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_80_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p080_is_happy_return_wit_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 3)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_80_spec l 0 )
.

Definition p080_is_happy_return_wit_5_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 3)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p080_is_happy_partial_solve_wit_1_pure := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_80_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p080_is_happy_partial_solve_wit_1_pure_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p080_is_happy_partial_solve_wit_1_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_80_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p080_is_happy_partial_solve_wit_1 := p080_is_happy_partial_solve_wit_1_pure -> p080_is_happy_partial_solve_wit_1_aux.

Definition p080_is_happy_partial_solve_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (retval >= 3) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((s_pre + (0 * sizeof(CHAR)))) # Char  |-> (Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre 0 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p080_is_happy_partial_solve_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 3)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_80_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (retval >= 3) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((s_pre + (1 * sizeof(CHAR)))) # Char  |-> (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre 1 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p080_is_happy_partial_solve_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i < len) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (happy_prefix i l ) ” 
  &&  “ (happy_adjacent i l ) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p080_is_happy_partial_solve_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : (3 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_80_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (2 <= i)) (PreH9 : (i <= len)) (PreH10 : (happy_prefix i l )) (PreH11 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i < len) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (happy_prefix i l ) ” 
  &&  “ (happy_adjacent i l ) ”
  &&  (((s_pre + ((i - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre (i - 1 ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p080_is_happy_partial_solve_wit_6 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ (i < len) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (happy_prefix i l ) ” 
  &&  “ (happy_adjacent i l ) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p080_is_happy_partial_solve_wit_7 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < len)) (PreH3 : (3 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_80_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (2 <= i)) (PreH10 : (i <= len)) (PreH11 : (happy_prefix i l )) (PreH12 : (happy_adjacent i l )) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth (i - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ (i < len) ” 
  &&  “ (3 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_80_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (2 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (happy_prefix i l ) ” 
  &&  “ (happy_adjacent i l ) ”
  &&  (((s_pre + ((i - 2 ) * sizeof(CHAR)))) # Char  |-> (Znth (i - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre (i - 2 ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p080_is_happy_safety_wit_1 : p080_is_happy_safety_wit_1.
Axiom proof_of_p080_is_happy_safety_wit_2 : p080_is_happy_safety_wit_2.
Axiom proof_of_p080_is_happy_safety_wit_3 : p080_is_happy_safety_wit_3.
Axiom proof_of_p080_is_happy_safety_wit_4 : p080_is_happy_safety_wit_4.
Axiom proof_of_p080_is_happy_safety_wit_5 : p080_is_happy_safety_wit_5.
Axiom proof_of_p080_is_happy_safety_wit_6 : p080_is_happy_safety_wit_6.
Axiom proof_of_p080_is_happy_safety_wit_7 : p080_is_happy_safety_wit_7.
Axiom proof_of_p080_is_happy_safety_wit_8 : p080_is_happy_safety_wit_8.
Axiom proof_of_p080_is_happy_safety_wit_9 : p080_is_happy_safety_wit_9.
Axiom proof_of_p080_is_happy_safety_wit_10 : p080_is_happy_safety_wit_10.
Axiom proof_of_p080_is_happy_safety_wit_11 : p080_is_happy_safety_wit_11.
Axiom proof_of_p080_is_happy_safety_wit_12 : p080_is_happy_safety_wit_12.
Axiom proof_of_p080_is_happy_safety_wit_13 : p080_is_happy_safety_wit_13.
Axiom proof_of_p080_is_happy_safety_wit_14 : p080_is_happy_safety_wit_14.
Axiom proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Axiom proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Axiom proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Axiom proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Axiom proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Axiom proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Axiom proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Axiom proof_of_p080_is_happy_partial_solve_wit_1_pure : p080_is_happy_partial_solve_wit_1_pure.
Axiom proof_of_p080_is_happy_partial_solve_wit_1 : p080_is_happy_partial_solve_wit_1.
Axiom proof_of_p080_is_happy_partial_solve_wit_2 : p080_is_happy_partial_solve_wit_2.
Axiom proof_of_p080_is_happy_partial_solve_wit_3 : p080_is_happy_partial_solve_wit_3.
Axiom proof_of_p080_is_happy_partial_solve_wit_4 : p080_is_happy_partial_solve_wit_4.
Axiom proof_of_p080_is_happy_partial_solve_wit_5 : p080_is_happy_partial_solve_wit_5.
Axiom proof_of_p080_is_happy_partial_solve_wit_6 : p080_is_happy_partial_solve_wit_6.
Axiom proof_of_p080_is_happy_partial_solve_wit_7 : p080_is_happy_partial_solve_wit_7.

End VC_Correct.
