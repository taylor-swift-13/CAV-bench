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
Require Import p132_is_nested.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p132_is_nested -----*)

Definition p132_is_nested_safety_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "state" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p132_is_nested_safety_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p132_is_nested_safety_wit_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_132_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (state = (subseq_state_prefix (i) (l)))) (PreH9 : (0 <= state)) (PreH10 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p132_is_nested_safety_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 0)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (91 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 91) ”
.

Definition p132_is_nested_safety_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p132_is_nested_safety_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 0)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p132_is_nested_safety_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 1)) (PreH2 : (state <> 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (91 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 91) ”
.

Definition p132_is_nested_safety_wit_8 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p132_is_nested_safety_wit_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 1)) (PreH2 : (state <> 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p132_is_nested_safety_wit_10 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 2)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (93 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 93) ”
.

Definition p132_is_nested_safety_wit_11 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p132_is_nested_safety_wit_12 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 2)) (PreH2 : (state <> 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p132_is_nested_safety_wit_13 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 3)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (93 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 93) ”
.

Definition p132_is_nested_safety_wit_14 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p132_is_nested_safety_wit_15 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 1)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_16 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_17 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 2)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_18 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_19 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 3)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_20 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_21 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> 4)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_22 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_23 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p132_is_nested_safety_wit_24 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_132_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (state = (subseq_state_prefix (i) (l)))) (PreH9 : (0 <= state)) (PreH10 : (state <= 4)) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p132_is_nested_safety_wit_25 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p132_is_nested_safety_wit_26 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "state" ) )) # Int  |-> state)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p132_is_nested_entail_wit_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 = (subseq_state_prefix (0) (l))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 4) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (0 = (subseq_state_prefix (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (0 = (subseq_state_prefix (0) (l)))
.

Definition p132_is_nested_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p132_is_nested_entail_wit_2_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (1 = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  TT && emp 
|--
  “ (1 = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (1 = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_entail_wit_2_2 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  TT && emp 
|--
  “ (0 = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 91)) (PreH2 : (state = 0)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_132_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (state = (subseq_state_prefix (i) (l)))) (PreH11 : (0 <= state)) (PreH12 : (state <= 4)) ,
  (0 = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_entail_wit_2_3 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (2 = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= 2) ” 
  &&  “ (2 <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  TT && emp 
|--
  “ (2 = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (2 = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_entail_wit_2_4 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  TT && emp 
|--
  “ (1 = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 91)) (PreH2 : (state = 1)) (PreH3 : (state <> 0)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_132_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (state = (subseq_state_prefix (i) (l)))) (PreH12 : (0 <= state)) (PreH13 : (state <= 4)) ,
  (1 = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_entail_wit_2_5 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (3 = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= 3) ” 
  &&  “ (3 <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  TT && emp 
|--
  “ (3 = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (3 = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_entail_wit_2_6 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  TT && emp 
|--
  “ (2 = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 93)) (PreH2 : (state = 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (2 = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_entail_wit_2_7 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (4 = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= 4) ” 
  &&  “ (4 <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  TT && emp 
|--
  “ (4 = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  (4 = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_entail_wit_2_8 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  TT && emp 
|--
  “ (3 = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_8_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 93)) (PreH2 : (state = 3)) (PreH3 : (state <> 2)) (PreH4 : (state <> 1)) (PreH5 : (state <> 0)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_132_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (state = (subseq_state_prefix (i) (l)))) (PreH14 : (0 <= state)) (PreH15 : (state <= 4)) ,
  (3 = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_entail_wit_2_9 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  TT && emp 
|--
  “ (state = (subseq_state_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p132_is_nested_entail_wit_2_9_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 3)) (PreH2 : (state <> 2)) (PreH3 : (state <> 1)) (PreH4 : (state <> 0)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (state = (subseq_state_prefix (i) (l)))) (PreH13 : (0 <= state)) (PreH14 : (state <= 4)) ,
  (state = (subseq_state_prefix ((i + 1 )) (l)))
.

Definition p132_is_nested_return_wit_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_132_spec l 0 ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  TT && emp 
|--
  “ (problem_132_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p132_is_nested_return_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  (problem_132_spec l 0 )
.

Definition p132_is_nested_return_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state <> 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p132_is_nested_return_wit_2 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_132_spec l 1 ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  TT && emp 
|--
  “ (problem_132_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p132_is_nested_return_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  (problem_132_spec l 1 )
.

Definition p132_is_nested_return_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (state = 4)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (state = (subseq_state_prefix (i) (l)))) (PreH10 : (0 <= state)) (PreH11 : (state <= 4)) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p132_is_nested_partial_solve_wit_1_pure := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p132_is_nested_partial_solve_wit_1_pure_split_goal_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_132_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "state" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p132_is_nested_partial_solve_wit_1_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_132_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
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
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p132_is_nested_partial_solve_wit_1 := p132_is_nested_partial_solve_wit_1_pure -> p132_is_nested_partial_solve_wit_1_aux.

Definition p132_is_nested_partial_solve_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (state: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_132_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (state = (subseq_state_prefix (i) (l)))) (PreH9 : (0 <= state)) (PreH10 : (state <= 4)) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_132_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (state = (subseq_state_prefix (i) (l))) ” 
  &&  “ (0 <= state) ” 
  &&  “ (state <= 4) ”
  &&  (((str_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i str_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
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
Axiom proof_of_p132_is_nested_safety_wit_19 : p132_is_nested_safety_wit_19.
Axiom proof_of_p132_is_nested_safety_wit_20 : p132_is_nested_safety_wit_20.
Axiom proof_of_p132_is_nested_safety_wit_21 : p132_is_nested_safety_wit_21.
Axiom proof_of_p132_is_nested_safety_wit_22 : p132_is_nested_safety_wit_22.
Axiom proof_of_p132_is_nested_safety_wit_23 : p132_is_nested_safety_wit_23.
Axiom proof_of_p132_is_nested_safety_wit_24 : p132_is_nested_safety_wit_24.
Axiom proof_of_p132_is_nested_safety_wit_25 : p132_is_nested_safety_wit_25.
Axiom proof_of_p132_is_nested_safety_wit_26 : p132_is_nested_safety_wit_26.
Axiom proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Axiom proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Axiom proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Axiom proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Axiom proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Axiom proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Axiom proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Axiom proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Axiom proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Axiom proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Axiom proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Axiom proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Axiom proof_of_p132_is_nested_partial_solve_wit_1_pure : p132_is_nested_partial_solve_wit_1_pure.
Axiom proof_of_p132_is_nested_partial_solve_wit_1 : p132_is_nested_partial_solve_wit_1.
Axiom proof_of_p132_is_nested_partial_solve_wit_2 : p132_is_nested_partial_solve_wit_2.

End VC_Correct.
