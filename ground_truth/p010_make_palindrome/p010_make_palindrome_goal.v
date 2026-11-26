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
Require Import p010_make_palindrome.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function is_pal_suffix -----*)

Definition is_pal_suffix_safety_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (PreH1 : (0 <= start_pre)) (PreH2 : (start_pre <= n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition is_pal_suffix_safety_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (PreH1 : (0 <= start_pre)) (PreH2 : (start_pre <= n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : ((Zlength (l)) = n_pre)) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_3 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (PreH1 : (start_pre = n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "j" ) )) # Int  |-> (n_pre - 1 ))
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_4 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_pal_suffix_safety_wit_5 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition is_pal_suffix_safety_wit_6 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_7 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition is_pal_suffix_safety_wit_8 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_9 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i >= j)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (start_pre <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < n_pre)) (PreH13 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_entail_wit_1 := 
(
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (PreH1 : (start_pre <> n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start_pre <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= (n_pre - 1 )) ” 
  &&  “ ((n_pre - 1 ) < n_pre) ” 
  &&  “ ((start_pre + (n_pre - 1 ) ) = ((n_pre + start_pre ) - 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (start_pre - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (PreH1 : (start_pre <> n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (start_pre - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition is_pal_suffix_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (PreH1 : (start_pre <> n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (start_pre - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))
.

Definition is_pal_suffix_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (PreH1 : (start_pre <> n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition is_pal_suffix_entail_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start_pre <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < n_pre) ” 
  &&  “ (((i + 1 ) + (j - 1 ) ) = ((n_pre + start_pre ) - 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((i + 1 ) - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition is_pal_suffix_return_wit_1 := 
(
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i >= j)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (start_pre <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < n_pre)) (PreH13 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 = 1) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i >= j)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (start_pre <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < n_pre)) (PreH13 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ,
  TT && emp 
|--
  “ (pal_suffix start_pre l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition is_pal_suffix_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i >= j)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (start_pre <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < n_pre)) (PreH13 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ,
  (pal_suffix start_pre l )
.

Definition is_pal_suffix_return_wit_1_split_goal_2 := 
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i >= j)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (start_pre <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < n_pre)) (PreH13 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition is_pal_suffix_return_wit_2 := 
(
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 = 0) ” 
  &&  “ ~((pal_suffix start_pre l )) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ,
  TT && emp 
|--
  “ ~((pal_suffix start_pre l )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition is_pal_suffix_return_wit_2_split_goal_1 := 
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ,
  ~((pal_suffix start_pre l ))
.

Definition is_pal_suffix_return_wit_2_split_goal_2 := 
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (i < j)) (PreH3 : (0 <= start_pre)) (PreH4 : (start_pre < n_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < INT_MAX)) (PreH7 : ((Zlength (l)) = n_pre)) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (start_pre <= i)) (PreH11 : (i <= n_pre)) (PreH12 : (0 <= j)) (PreH13 : (j < n_pre)) (PreH14 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition is_pal_suffix_return_wit_3 := 
(
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (PreH1 : (start_pre = n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 = 1) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (PreH1 : (start_pre = n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (pal_suffix n_pre l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition is_pal_suffix_return_wit_3_split_goal_1 := 
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (PreH1 : (start_pre = n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (pal_suffix n_pre l )
.

Definition is_pal_suffix_return_wit_3_split_goal_2 := 
forall (n_pre: Z) (start_pre: Z) (l: (@list Z)) (PreH1 : (start_pre = n_pre)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition is_pal_suffix_partial_solve_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i < j)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (start_pre <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < n_pre)) (PreH13 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((n_pre + start_pre ) - 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition is_pal_suffix_partial_solve_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i < j)) (PreH2 : (0 <= start_pre)) (PreH3 : (start_pre < n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : ((Zlength (l)) = n_pre)) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (start_pre <= i)) (PreH10 : (i <= n_pre)) (PreH11 : (0 <= j)) (PreH12 : (j < n_pre)) (PreH13 : ((i + j ) = ((n_pre + start_pre ) - 1 ))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ,
  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((n_pre + start_pre ) - 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((s_pre + (j * sizeof(CHAR)))) # Char  |-> (Znth j (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre j 0 (n_pre + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

(*----- Function p010_make_palindrome -----*)

Definition p010_make_palindrome_safety_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH2 : (retval = 1)) (PreH3 : (pal_suffix i l )) (PreH4 : (best = len)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_10_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= best)) (PreH15 : (best <= len)) (PreH16 : (best = len)) (PreH17 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH2 : (retval = 0)) (PreH3 : ~((pal_suffix i l ))) (PreH4 : (best = len)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_10_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= best)) (PreH15 : (best <= len)) (PreH16 : (best = len)) (PreH17 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (pal_suffix i l )) (PreH5 : (best = len)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < (INT_MAX ÷ 2 ))) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_10_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= best)) (PreH16 : (best <= len)) (PreH17 : (best = len)) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval = 0)) (PreH4 : ~((pal_suffix i l ))) (PreH5 : (best = len)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < (INT_MAX ÷ 2 ))) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_10_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= best)) (PreH16 : (best <= len)) (PreH17 : (best = len)) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_8 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (pal_suffix i l )) (PreH5 : (best = len)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < (INT_MAX ÷ 2 ))) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_10_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= best)) (PreH16 : (best <= len)) (PreH17 : (best = len)) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (retval = 0)) (PreH4 : ~((pal_suffix i l ))) (PreH5 : (best = len)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < (INT_MAX ÷ 2 ))) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_10_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= best)) (PreH16 : (best <= len)) (PreH17 : (best = len)) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_10 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_11 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_12 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_13 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_14 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((len + 0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + 0 )) ”
.

Definition p010_make_palindrome_safety_wit_15 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((len + best ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + best )) ”
.

Definition p010_make_palindrome_safety_wit_16 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + 0 ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (((len + 0 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len + 0 ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_17 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + 0 ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_18 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len + best ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_19 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_20 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best = len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best = len)) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.undef_full retval ((len + 0 ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_len" ) )) # Int  |-> (len + 0 ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_21 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best <> len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best < len)) (PreH16 : (best < i)) (PreH17 : (pal_suffix best l )) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  (CharArray.undef_full retval ((len + best ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_22 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (first_pal_suffix best l )) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (i <= out_len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l) (0)) <> 0))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_23 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (0 <= best)) (PreH10 : (best <= len)) (PreH11 : (out_len = (len + best ))) (PreH12 : (out <> 0)) (PreH13 : (0 <= out_len)) (PreH14 : (out_len < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (i <= out_len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l) (0)) <> 0))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0))))) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_24 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (k < best)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (i = len)) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k <= best)) (PreH18 : ((len + k ) <= out_len)) (PreH19 : ((Zlength (out_l)) = (len + k ))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ ((len + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + k )) ”
.

Definition p010_make_palindrome_safety_wit_25 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (k < best)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (i = len)) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k <= best)) (PreH18 : ((len + k ) <= out_len)) (PreH19 : ((Zlength (out_l)) = (len + k ))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (((best - 1 ) - k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((best - 1 ) - k )) ”
.

Definition p010_make_palindrome_safety_wit_26 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (k < best)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (i = len)) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k <= best)) (PreH18 : ((len + k ) <= out_len)) (PreH19 : ((Zlength (out_l)) = (len + k ))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ ((best - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (best - 1 )) ”
.

Definition p010_make_palindrome_safety_wit_27 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (k < best)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (i = len)) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k <= best)) (PreH18 : ((len + k ) <= out_len)) (PreH19 : ((Zlength (out_l)) = (len + k ))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_28 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= (len + k ))) (PreH3 : (k < best)) (PreH4 : (0 <= len)) (PreH5 : (len < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_10_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH10 : (first_pal_suffix best l )) (PreH11 : (i = len)) (PreH12 : (0 <= best)) (PreH13 : (best <= len)) (PreH14 : (out_len = (len + best ))) (PreH15 : (out <> 0)) (PreH16 : (0 <= out_len)) (PreH17 : (out_len < INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k <= best)) (PreH20 : ((len + k ) <= out_len)) (PreH21 : ((Zlength (out_l)) = (len + k ))) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH23 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH24 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((len + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_29 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (k >= best)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (i = len)) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k <= best)) (PreH18 : ((len + k ) <= out_len)) (PreH19 : ((Zlength (out_l)) = (len + k ))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_entail_wit_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= len) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ~((pal_suffix t l ))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p010_make_palindrome_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ~((pal_suffix t l )))
.

Definition p010_make_palindrome_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p010_make_palindrome_entail_wit_2_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (pal_suffix i l )) (PreH5 : (best = len)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < (INT_MAX ÷ 2 ))) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_10_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= best)) (PreH16 : (best <= len)) (PreH17 : (best = len)) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (i < len) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < i)) -> ~((pal_suffix t_2 l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (pal_suffix i l )) (PreH5 : (best = len)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < (INT_MAX ÷ 2 ))) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_10_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= best)) (PreH16 : (best <= len)) (PreH17 : (best = len)) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  TT && emp 
|--
  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < i)) -> ~((pal_suffix t_2 l ))) ”
  &&  emp
).

Definition p010_make_palindrome_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (pal_suffix i l )) (PreH5 : (best = len)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < (INT_MAX ÷ 2 ))) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_10_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= best)) (PreH16 : (best <= len)) (PreH17 : (best = len)) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < i)) -> ~((pal_suffix t_2 l )))
.

Definition p010_make_palindrome_entail_wit_2_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (retval = 0)) (PreH4 : ~((pal_suffix i l ))) (PreH5 : (best = len)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < (INT_MAX ÷ 2 ))) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_10_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= best)) (PreH16 : (best <= len)) (PreH17 : (best = len)) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (i + 1 ))) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p010_make_palindrome_entail_wit_2_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < best)) -> ~((pal_suffix t_2 l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (best < len) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < best)) -> ~((pal_suffix t_2 l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p010_make_palindrome_entail_wit_3_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best = len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best = len)) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.undef_full retval ((len + 0 ) + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix 0 l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 0 ) = (len + 0 )) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 0 )) ” 
  &&  “ ((len + 0 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= (len + 0 )) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < 0)) -> ((Znth (p) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < 0)) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0)))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 ((len + 0 ) + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best = len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best = len)) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  TT && emp 
|--
  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < 0)) -> ((Znth (p_2) ((@nil Z)) (0)) = (Znth (p_2) (l) (0)))) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < 0)) -> ((Znth (p) ((@nil Z)) (0)) <> 0)) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (first_pal_suffix 0 l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p010_make_palindrome_entail_wit_3_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best = len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best = len)) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < 0)) -> ((Znth (p_2) ((@nil Z)) (0)) = (Znth (p_2) (l) (0))))
.

Definition p010_make_palindrome_entail_wit_3_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best = len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best = len)) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  forall (p: Z) , (((0 <= p) /\ (p < 0)) -> ((Znth (p) ((@nil Z)) (0)) <> 0))
.

Definition p010_make_palindrome_entail_wit_3_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best = len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best = len)) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((Zlength ((@nil Z))) = 0)
.

Definition p010_make_palindrome_entail_wit_3_1_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best = len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best = len)) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (first_pal_suffix 0 l )
.

Definition p010_make_palindrome_entail_wit_3_1_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best = len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best = len)) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p010_make_palindrome_entail_wit_3_2 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best <> len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best < len)) (PreH16 : (best < i)) (PreH17 : (pal_suffix best l )) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  (CharArray.undef_full retval ((len + best ) + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((len + best ) = (len + best )) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= (len + best )) ” 
  &&  “ ((len + best ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= (len + best )) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < 0)) -> ((Znth (p) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < 0)) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0)))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 ((len + best ) + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best <> len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best < len)) (PreH16 : (best < i)) (PreH17 : (pal_suffix best l )) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  TT && emp 
|--
  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < 0)) -> ((Znth (p_2) ((@nil Z)) (0)) = (Znth (p_2) (l) (0)))) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < 0)) -> ((Znth (p) ((@nil Z)) (0)) <> 0)) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p010_make_palindrome_entail_wit_3_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best <> len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best < len)) (PreH16 : (best < i)) (PreH17 : (pal_suffix best l )) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < 0)) -> ((Znth (p_2) ((@nil Z)) (0)) = (Znth (p_2) (l) (0))))
.

Definition p010_make_palindrome_entail_wit_3_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best <> len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best < len)) (PreH16 : (best < i)) (PreH17 : (pal_suffix best l )) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  forall (p: Z) , (((0 <= p) /\ (p < 0)) -> ((Znth (p) ((@nil Z)) (0)) <> 0))
.

Definition p010_make_palindrome_entail_wit_3_2_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best <> len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best < len)) (PreH16 : (best < i)) (PreH17 : (pal_suffix best l )) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  ((Zlength ((@nil Z))) = 0)
.

Definition p010_make_palindrome_entail_wit_3_2_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best <> len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best < len)) (PreH16 : (best < i)) (PreH17 : (pal_suffix best l )) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  (first_pal_suffix best l )
.

Definition p010_make_palindrome_entail_wit_3_2_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (best <> len)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (best < len)) (PreH16 : (best < i)) (PreH17 : (pal_suffix best l )) (PreH18 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p010_make_palindrome_entail_wit_4 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (first_pal_suffix best l )) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (i <= out_len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l_2) (0)) <> 0))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l_2) (0)) = (Znth (p_2) (l) (0))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((i + 1 ) <= out_len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < (i + 1 ))) -> ((Znth (p) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (i + 1 ))) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0)))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (first_pal_suffix best l )) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (i <= out_len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l_2) (0)) <> 0))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l_2) (0)) = (Znth (p_2) (l) (0))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p010_make_palindrome_entail_wit_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (first_pal_suffix best l )) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (i <= out_len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l_2) (0)) <> 0))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l_2) (0)) = (Znth (p_2) (l) (0))))) ,
  ((Zlength ((app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))))) = (i + 1 ))
.

Definition p010_make_palindrome_entail_wit_5 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (0 <= best)) (PreH10 : (best <= len)) (PreH11 : (out_len = (len + best ))) (PreH12 : (out <> 0)) (PreH13 : (0 <= out_len)) (PreH14 : (out_len < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (i <= out_len)) (PreH18 : ((Zlength (out_l_2)) = i)) (PreH19 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < i)) -> ((Znth (p_5) (out_l_2) (0)) <> 0))) (PreH20 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < i)) -> ((Znth (p_6) (out_l_2) (0)) = (Znth (p_6) (l) (0))))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l_2 )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= best) ” 
  &&  “ ((len + 0 ) <= out_len) ” 
  &&  “ ((Zlength (out_l)) = (len + 0 )) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + 0 ))) -> ((Znth (p_2) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0)))) ” 
  &&  “ forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < 0)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0)))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + 0 ) out_l )
  **  (CharArray.undef_seg out (len + 0 ) (out_len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (0 <= best)) (PreH10 : (best <= len)) (PreH11 : (out_len = (len + best ))) (PreH12 : (out <> 0)) (PreH13 : (0 <= out_len)) (PreH14 : (out_len < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (i <= out_len)) (PreH18 : ((Zlength (out_l_2)) = i)) (PreH19 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < i)) -> ((Znth (p_5) (out_l_2) (0)) <> 0))) (PreH20 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < i)) -> ((Znth (p_6) (out_l_2) (0)) = (Znth (p_6) (l) (0))))) ,
  (CharArray.full out i out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= best) ” 
  &&  “ ((len + 0 ) <= out_len) ” 
  &&  “ ((Zlength (out_l)) = (len + 0 )) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + 0 ))) -> ((Znth (p_2) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0)))) ” 
  &&  “ forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < 0)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0)))) ”
  &&  (CharArray.full out (len + 0 ) out_l )
).

Definition p010_make_palindrome_entail_wit_6 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= (len + k ))) (PreH3 : (k < best)) (PreH4 : (0 <= len)) (PreH5 : (len < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_10_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH10 : (first_pal_suffix best l )) (PreH11 : (i = len)) (PreH12 : (0 <= best)) (PreH13 : (best <= len)) (PreH14 : (out_len = (len + best ))) (PreH15 : (out <> 0)) (PreH16 : (0 <= out_len)) (PreH17 : (out_len < INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k <= best)) (PreH20 : ((len + k ) <= out_len)) (PreH21 : ((Zlength (out_l_2)) = (len + k ))) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l_2) (0)) <> 0))) (PreH23 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l_2) (0)) = (Znth (p_3) (l) (0))))) (PreH24 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((len + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= best) ” 
  &&  “ ((len + (k + 1 ) ) <= out_len) ” 
  &&  “ ((Zlength (out_l)) = (len + (k + 1 ) )) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + (k + 1 ) ))) -> ((Znth (p_2) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0)))) ” 
  &&  “ forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (k + 1 ))) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0)))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + (k + 1 ) ) out_l )
  **  (CharArray.undef_seg out (len + (k + 1 ) ) (out_len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= ((len + k ) + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (0 <= (len + k ))) (PreH4 : (k < best)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH11 : (first_pal_suffix best l )) (PreH12 : (i = len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (out_len = (len + best ))) (PreH16 : (out <> 0)) (PreH17 : (0 <= out_len)) (PreH18 : (out_len < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k <= best)) (PreH21 : ((len + k ) <= out_len)) (PreH22 : ((Zlength (out_l_2)) = (len + k ))) (PreH23 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l_2) (0)) <> 0))) (PreH24 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l_2) (0)) = (Znth (p_3) (l) (0))))) (PreH25 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= best) ” 
  &&  “ ((len + (k + 1 ) ) <= out_len) ” 
  &&  “ ((Zlength (out_l)) = (len + (k + 1 ) )) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + (k + 1 ) ))) -> ((Znth (p_2) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0)))) ” 
  &&  “ forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (k + 1 ))) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0)))) ”
  &&  (CharArray.full out (len + (k + 1 ) ) out_l )
).

Definition p010_make_palindrome_entail_wit_7 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= (len + k ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (k >= best)) (PreH4 : (0 <= len)) (PreH5 : (len < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_10_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (l) (0)) <> 0))) (PreH10 : (first_pal_suffix best l )) (PreH11 : (i = len)) (PreH12 : (0 <= best)) (PreH13 : (best <= len)) (PreH14 : (out_len = (len + best ))) (PreH15 : (out <> 0)) (PreH16 : (0 <= out_len)) (PreH17 : (out_len < INT_MAX)) (PreH18 : (0 <= k)) (PreH19 : (k <= best)) (PreH20 : ((len + k ) <= out_len)) (PreH21 : ((Zlength (out_l_2)) = (len + k ))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (len + k ))) -> ((Znth (p_4) (out_l_2) (0)) <> 0))) (PreH23 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < len)) -> ((Znth (p_5) (out_l_2) (0)) = (Znth (p_5) (l) (0))))) (PreH24 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < k)) -> ((Znth ((len + p_6 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_6 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((len + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (i = len) ” 
  &&  “ (k = best) ” 
  &&  “ (out_l = (make_pal_output (best) (l))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (Zlength (out_l))) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (Zlength (out_l)))) -> ((Znth (p_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= ((len + k ) + 1 ))) (PreH2 : (0 <= (len + k ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (k >= best)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (l) (0)) <> 0))) (PreH11 : (first_pal_suffix best l )) (PreH12 : (i = len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (out_len = (len + best ))) (PreH16 : (out <> 0)) (PreH17 : (0 <= out_len)) (PreH18 : (out_len < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k <= best)) (PreH21 : ((len + k ) <= out_len)) (PreH22 : ((Zlength (out_l_2)) = (len + k ))) (PreH23 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (len + k ))) -> ((Znth (p_4) (out_l_2) (0)) <> 0))) (PreH24 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < len)) -> ((Znth (p_5) (out_l_2) (0)) = (Znth (p_5) (l) (0))))) (PreH25 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < k)) -> ((Znth ((len + p_6 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_6 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  “ (problem_10_spec l (make_pal_output (best) (l)) ) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (Zlength ((make_pal_output (best) (l)))))) -> ((Znth (p_2) ((make_pal_output (best) (l))) (0)) <> 0)) ” 
  &&  “ ((len + best ) = (Zlength ((make_pal_output (best) (l))))) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (out_len + 1 ) (app ((make_pal_output (best) (l))) ((cons (0) ((@nil Z))))) )
).

Definition p010_make_palindrome_entail_wit_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= ((len + k ) + 1 ))) (PreH2 : (0 <= (len + k ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (k >= best)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (l) (0)) <> 0))) (PreH11 : (first_pal_suffix best l )) (PreH12 : (i = len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (out_len = (len + best ))) (PreH16 : (out <> 0)) (PreH17 : (0 <= out_len)) (PreH18 : (out_len < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k <= best)) (PreH21 : ((len + k ) <= out_len)) (PreH22 : ((Zlength (out_l_2)) = (len + k ))) (PreH23 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (len + k ))) -> ((Znth (p_4) (out_l_2) (0)) <> 0))) (PreH24 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < len)) -> ((Znth (p_5) (out_l_2) (0)) = (Znth (p_5) (l) (0))))) (PreH25 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < k)) -> ((Znth ((len + p_6 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_6 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  “ (problem_10_spec l (make_pal_output (best) (l)) ) ”
.

Definition p010_make_palindrome_entail_wit_7_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= ((len + k ) + 1 ))) (PreH2 : (0 <= (len + k ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (k >= best)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (l) (0)) <> 0))) (PreH11 : (first_pal_suffix best l )) (PreH12 : (i = len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (out_len = (len + best ))) (PreH16 : (out <> 0)) (PreH17 : (0 <= out_len)) (PreH18 : (out_len < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k <= best)) (PreH21 : ((len + k ) <= out_len)) (PreH22 : ((Zlength (out_l_2)) = (len + k ))) (PreH23 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (len + k ))) -> ((Znth (p_4) (out_l_2) (0)) <> 0))) (PreH24 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < len)) -> ((Znth (p_5) (out_l_2) (0)) = (Znth (p_5) (l) (0))))) (PreH25 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < k)) -> ((Znth ((len + p_6 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_6 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (Zlength ((make_pal_output (best) (l)))))) -> ((Znth (p_2) ((make_pal_output (best) (l))) (0)) <> 0)) ”
.

Definition p010_make_palindrome_entail_wit_7_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= ((len + k ) + 1 ))) (PreH2 : (0 <= (len + k ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (k >= best)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (l) (0)) <> 0))) (PreH11 : (first_pal_suffix best l )) (PreH12 : (i = len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (out_len = (len + best ))) (PreH16 : (out <> 0)) (PreH17 : (0 <= out_len)) (PreH18 : (out_len < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k <= best)) (PreH21 : ((len + k ) <= out_len)) (PreH22 : ((Zlength (out_l_2)) = (len + k ))) (PreH23 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (len + k ))) -> ((Znth (p_4) (out_l_2) (0)) <> 0))) (PreH24 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < len)) -> ((Znth (p_5) (out_l_2) (0)) = (Znth (p_5) (l) (0))))) (PreH25 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < k)) -> ((Znth ((len + p_6 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_6 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  “ ((len + best ) = (Zlength ((make_pal_output (best) (l))))) ”
.

Definition p010_make_palindrome_entail_wit_7_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= ((len + k ) + 1 ))) (PreH2 : (0 <= (len + k ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (k >= best)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (l) (0)) <> 0))) (PreH11 : (first_pal_suffix best l )) (PreH12 : (i = len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (out_len = (len + best ))) (PreH16 : (out <> 0)) (PreH17 : (0 <= out_len)) (PreH18 : (out_len < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k <= best)) (PreH21 : ((len + k ) <= out_len)) (PreH22 : ((Zlength (out_l_2)) = (len + k ))) (PreH23 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (len + k ))) -> ((Znth (p_4) (out_l_2) (0)) <> 0))) (PreH24 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < len)) -> ((Znth (p_5) (out_l_2) (0)) = (Znth (p_5) (l) (0))))) (PreH25 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < k)) -> ((Znth ((len + p_6 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_6 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ”
.

Definition p010_make_palindrome_entail_wit_7_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= ((len + k ) + 1 ))) (PreH2 : (0 <= (len + k ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (k >= best)) (PreH5 : (0 <= len)) (PreH6 : (len < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_10_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (l) (0)) <> 0))) (PreH11 : (first_pal_suffix best l )) (PreH12 : (i = len)) (PreH13 : (0 <= best)) (PreH14 : (best <= len)) (PreH15 : (out_len = (len + best ))) (PreH16 : (out <> 0)) (PreH17 : (0 <= out_len)) (PreH18 : (out_len < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k <= best)) (PreH21 : ((len + k ) <= out_len)) (PreH22 : ((Zlength (out_l_2)) = (len + k ))) (PreH23 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < (len + k ))) -> ((Znth (p_4) (out_l_2) (0)) <> 0))) (PreH24 : forall (p_5: Z) , (((0 <= p_5) /\ (p_5 < len)) -> ((Znth (p_5) (out_l_2) (0)) = (Znth (p_5) (l) (0))))) (PreH25 : forall (p_6: Z) , (((0 <= p_6) /\ (p_6 < k)) -> ((Znth ((len + p_6 )) (out_l_2) (0)) = (Znth (((best - 1 ) - p_6 )) (l) (0))))) ,
  (CharArray.full out ((len + k ) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  (CharArray.full out (out_len + 1 ) (app ((make_pal_output (best) (l))) ((cons (0) ((@nil Z))))) )
.

Definition p010_make_palindrome_return_wit_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (best: Z) (i: Z) (k_3: Z) (out: Z) (out_len: Z) (PreH1 : (0 <= len)) (PreH2 : (len < (INT_MAX ÷ 2 ))) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_10_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH7 : (first_pal_suffix best l )) (PreH8 : (0 <= best)) (PreH9 : (best <= len)) (PreH10 : (i = len)) (PreH11 : (k_3 = best)) (PreH12 : (out_l_2 = (make_pal_output (best) (l)))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (out_len = (Zlength (out_l_2)))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (Zlength (out_l_2)))) -> ((Znth (p_2) (out_l_2) (0)) <> 0))) (PreH18 : (problem_10_spec l out_l_2 )) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (best: Z) (i: Z) (k_3: Z) (out: Z) (out_len: Z) (PreH1 : (0 <= (out_len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (0 <= best)) (PreH10 : (best <= len)) (PreH11 : (i = len)) (PreH12 : (k_3 = best)) (PreH13 : (out_l_2 = (make_pal_output (best) (l)))) (PreH14 : (out <> 0)) (PreH15 : (0 <= out_len)) (PreH16 : (out_len < INT_MAX)) (PreH17 : (out_len = (Zlength (out_l_2)))) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (Zlength (out_l_2)))) -> ((Znth (p_2) (out_l_2) (0)) <> 0))) (PreH19 : (problem_10_spec l out_l_2 )) ,
  (CharArray.full out (out_len + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p010_make_palindrome_partial_solve_wit_1_pure := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < (INT_MAX ÷ 2 ))) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_10_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p010_make_palindrome_partial_solve_wit_1_pure_split_goal_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p010_make_palindrome_partial_solve_wit_1_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < (INT_MAX ÷ 2 ))) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_10_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p010_make_palindrome_partial_solve_wit_1 := p010_make_palindrome_partial_solve_wit_1_pure -> p010_make_palindrome_partial_solve_wit_1_aux.

Definition p010_make_palindrome_partial_solve_wit_2_pure := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (best >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (0 <= (len + 1 ))) (PreH8 : (best = len)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_10_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= best)) (PreH19 : (best <= len)) (PreH20 : (best = len)) (PreH21 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p010_make_palindrome_partial_solve_wit_2_pure_split_goal_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (best >= INT_MIN)) (PreH5 : (i >= INT_MIN)) (PreH6 : (len >= INT_MIN)) (PreH7 : (0 <= (len + 1 ))) (PreH8 : (best = len)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_10_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= best)) (PreH19 : (best <= len)) (PreH20 : (best = len)) (PreH21 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p010_make_palindrome_partial_solve_wit_2_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p010_make_palindrome_partial_solve_wit_2 := p010_make_palindrome_partial_solve_wit_2_pure -> p010_make_palindrome_partial_solve_wit_2_aux.

Definition p010_make_palindrome_partial_solve_wit_3_pure := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + 0 ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (((len + 0 ) + 1 ) > 0) ”
.

Definition p010_make_palindrome_partial_solve_wit_3_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best = len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best = len)) (PreH14 : forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (((len + 0 ) + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p010_make_palindrome_partial_solve_wit_3 := p010_make_palindrome_partial_solve_wit_3_pure -> p010_make_palindrome_partial_solve_wit_3_aux.

Definition p010_make_palindrome_partial_solve_wit_4_pure := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (((len + best ) + 1 ) > 0) ”
.

Definition p010_make_palindrome_partial_solve_wit_4_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (PreH1 : (best <> len)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (best < len)) (PreH14 : (best < i)) (PreH15 : (pal_suffix best l )) (PreH16 : forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l )))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (((len + best ) + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (best < len) ” 
  &&  “ (best < i) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p010_make_palindrome_partial_solve_wit_4 := p010_make_palindrome_partial_solve_wit_4_pure -> p010_make_palindrome_partial_solve_wit_4_aux.

Definition p010_make_palindrome_partial_solve_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (i < len)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (0 <= best)) (PreH10 : (best <= len)) (PreH11 : (out_len = (len + best ))) (PreH12 : (out <> 0)) (PreH13 : (0 <= out_len)) (PreH14 : (out_len < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (i <= out_len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l) (0)) <> 0))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0))))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (i <= out_len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0)))) ”
  &&  (((str_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i str_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (i: Z) (out: Z) (out_len: Z) (best: Z) (PreH1 : (i < len)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (0 <= best)) (PreH10 : (best <= len)) (PreH11 : (out_len = (len + best ))) (PreH12 : (out <> 0)) (PreH13 : (0 <= out_len)) (PreH14 : (out_len < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (i <= out_len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l) (0)) <> 0))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0))))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (i <= out_len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < i)) -> ((Znth (p) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < i)) -> ((Znth (p_2) (out_l) (0)) = (Znth (p_2) (l) (0)))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (out_len + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p010_make_palindrome_partial_solve_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (k < best)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (i = len)) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k <= best)) (PreH18 : ((len + k ) <= out_len)) (PreH19 : ((Zlength (out_l)) = (len + k ))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ ((len + k ) <= out_len) ” 
  &&  “ ((Zlength (out_l)) = (len + k )) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0)))) ” 
  &&  “ forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0)))) ”
  &&  (((str_pre + (((best - 1 ) - k ) * sizeof(CHAR)))) # Char  |-> (Znth ((best - 1 ) - k ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i str_pre ((best - 1 ) - k ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_8 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (0 <= (len + k ))) (PreH2 : (k < best)) (PreH3 : (0 <= len)) (PreH4 : (len < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_10_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH9 : (first_pal_suffix best l )) (PreH10 : (i = len)) (PreH11 : (0 <= best)) (PreH12 : (best <= len)) (PreH13 : (out_len = (len + best ))) (PreH14 : (out <> 0)) (PreH15 : (0 <= out_len)) (PreH16 : (out_len < INT_MAX)) (PreH17 : (0 <= k)) (PreH18 : (k <= best)) (PreH19 : ((len + k ) <= out_len)) (PreH20 : ((Zlength (out_l)) = (len + k ))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH22 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH23 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ ((len + k ) <= out_len) ” 
  &&  “ ((Zlength (out_l)) = (len + k )) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0)))) ” 
  &&  “ forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0)))) ”
  &&  (((out + ((len + k ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out (len + k ) (len + k ) (out_len + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
.

Definition p010_make_palindrome_partial_solve_wit_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (out: Z) (out_len: Z) (i: Z) (best: Z) (PreH1 : (k >= best)) (PreH2 : (0 <= len)) (PreH3 : (len < (INT_MAX ÷ 2 ))) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_10_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0))) (PreH8 : (first_pal_suffix best l )) (PreH9 : (i = len)) (PreH10 : (0 <= best)) (PreH11 : (best <= len)) (PreH12 : (out_len = (len + best ))) (PreH13 : (out <> 0)) (PreH14 : (0 <= out_len)) (PreH15 : (out_len < INT_MAX)) (PreH16 : (0 <= k)) (PreH17 : (k <= best)) (PreH18 : ((len + k ) <= out_len)) (PreH19 : ((Zlength (out_l)) = (len + k ))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0))) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0))))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0))))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= (len + k )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (k >= best) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < len)) -> ((Znth (p) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ ((len + k ) <= out_len) ” 
  &&  “ ((Zlength (out_l)) = (len + k )) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < (len + k ))) -> ((Znth (p_2) (out_l) (0)) <> 0)) ” 
  &&  “ forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < len)) -> ((Znth (p_3) (out_l) (0)) = (Znth (p_3) (l) (0)))) ” 
  &&  “ forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < k)) -> ((Znth ((len + p_4 )) (out_l) (0)) = (Znth (((best - 1 ) - p_4 )) (l) (0)))) ”
  &&  (((out + (out_len * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out out_len (len + k ) (out_len + 1 ) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + k ) out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_is_pal_suffix_safety_wit_1 : is_pal_suffix_safety_wit_1.
Axiom proof_of_is_pal_suffix_safety_wit_2 : is_pal_suffix_safety_wit_2.
Axiom proof_of_is_pal_suffix_safety_wit_3 : is_pal_suffix_safety_wit_3.
Axiom proof_of_is_pal_suffix_safety_wit_4 : is_pal_suffix_safety_wit_4.
Axiom proof_of_is_pal_suffix_safety_wit_5 : is_pal_suffix_safety_wit_5.
Axiom proof_of_is_pal_suffix_safety_wit_6 : is_pal_suffix_safety_wit_6.
Axiom proof_of_is_pal_suffix_safety_wit_7 : is_pal_suffix_safety_wit_7.
Axiom proof_of_is_pal_suffix_safety_wit_8 : is_pal_suffix_safety_wit_8.
Axiom proof_of_is_pal_suffix_safety_wit_9 : is_pal_suffix_safety_wit_9.
Axiom proof_of_is_pal_suffix_entail_wit_1 : is_pal_suffix_entail_wit_1.
Axiom proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Axiom proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Axiom proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Axiom proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Axiom proof_of_is_pal_suffix_partial_solve_wit_1 : is_pal_suffix_partial_solve_wit_1.
Axiom proof_of_is_pal_suffix_partial_solve_wit_2 : is_pal_suffix_partial_solve_wit_2.
Axiom proof_of_p010_make_palindrome_safety_wit_1 : p010_make_palindrome_safety_wit_1.
Axiom proof_of_p010_make_palindrome_safety_wit_2 : p010_make_palindrome_safety_wit_2.
Axiom proof_of_p010_make_palindrome_safety_wit_3 : p010_make_palindrome_safety_wit_3.
Axiom proof_of_p010_make_palindrome_safety_wit_4 : p010_make_palindrome_safety_wit_4.
Axiom proof_of_p010_make_palindrome_safety_wit_5 : p010_make_palindrome_safety_wit_5.
Axiom proof_of_p010_make_palindrome_safety_wit_6 : p010_make_palindrome_safety_wit_6.
Axiom proof_of_p010_make_palindrome_safety_wit_7 : p010_make_palindrome_safety_wit_7.
Axiom proof_of_p010_make_palindrome_safety_wit_8 : p010_make_palindrome_safety_wit_8.
Axiom proof_of_p010_make_palindrome_safety_wit_9 : p010_make_palindrome_safety_wit_9.
Axiom proof_of_p010_make_palindrome_safety_wit_10 : p010_make_palindrome_safety_wit_10.
Axiom proof_of_p010_make_palindrome_safety_wit_11 : p010_make_palindrome_safety_wit_11.
Axiom proof_of_p010_make_palindrome_safety_wit_12 : p010_make_palindrome_safety_wit_12.
Axiom proof_of_p010_make_palindrome_safety_wit_13 : p010_make_palindrome_safety_wit_13.
Axiom proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Axiom proof_of_p010_make_palindrome_safety_wit_15 : p010_make_palindrome_safety_wit_15.
Axiom proof_of_p010_make_palindrome_safety_wit_16 : p010_make_palindrome_safety_wit_16.
Axiom proof_of_p010_make_palindrome_safety_wit_17 : p010_make_palindrome_safety_wit_17.
Axiom proof_of_p010_make_palindrome_safety_wit_18 : p010_make_palindrome_safety_wit_18.
Axiom proof_of_p010_make_palindrome_safety_wit_19 : p010_make_palindrome_safety_wit_19.
Axiom proof_of_p010_make_palindrome_safety_wit_20 : p010_make_palindrome_safety_wit_20.
Axiom proof_of_p010_make_palindrome_safety_wit_21 : p010_make_palindrome_safety_wit_21.
Axiom proof_of_p010_make_palindrome_safety_wit_22 : p010_make_palindrome_safety_wit_22.
Axiom proof_of_p010_make_palindrome_safety_wit_23 : p010_make_palindrome_safety_wit_23.
Axiom proof_of_p010_make_palindrome_safety_wit_24 : p010_make_palindrome_safety_wit_24.
Axiom proof_of_p010_make_palindrome_safety_wit_25 : p010_make_palindrome_safety_wit_25.
Axiom proof_of_p010_make_palindrome_safety_wit_26 : p010_make_palindrome_safety_wit_26.
Axiom proof_of_p010_make_palindrome_safety_wit_27 : p010_make_palindrome_safety_wit_27.
Axiom proof_of_p010_make_palindrome_safety_wit_28 : p010_make_palindrome_safety_wit_28.
Axiom proof_of_p010_make_palindrome_safety_wit_29 : p010_make_palindrome_safety_wit_29.
Axiom proof_of_p010_make_palindrome_entail_wit_1 : p010_make_palindrome_entail_wit_1.
Axiom proof_of_p010_make_palindrome_entail_wit_2_1 : p010_make_palindrome_entail_wit_2_1.
Axiom proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Axiom proof_of_p010_make_palindrome_entail_wit_2_3 : p010_make_palindrome_entail_wit_2_3.
Axiom proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Axiom proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Axiom proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Axiom proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Axiom proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Axiom proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Axiom proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_1 : p010_make_palindrome_partial_solve_wit_1.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_2 : p010_make_palindrome_partial_solve_wit_2.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_3_pure : p010_make_palindrome_partial_solve_wit_3_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_3 : p010_make_palindrome_partial_solve_wit_3.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_4_pure : p010_make_palindrome_partial_solve_wit_4_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_4 : p010_make_palindrome_partial_solve_wit_4.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_5 : p010_make_palindrome_partial_solve_wit_5.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_6 : p010_make_palindrome_partial_solve_wit_6.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_7 : p010_make_palindrome_partial_solve_wit_7.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_8 : p010_make_palindrome_partial_solve_wit_8.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_9 : p010_make_palindrome_partial_solve_wit_9.

End VC_Correct.
