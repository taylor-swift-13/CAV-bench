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
Require Import p154_cycpattern_check.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function rotation_match_at -----*)

Definition rotation_match_at_safety_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotation_match_at_safety_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "ok" ) )) # Int  |-> 1)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotation_match_at_safety_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 1)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((shift_pre + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (shift_pre + j )) ”
.

Definition rotation_match_at_safety_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j < m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 0)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ((( &( "idx" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((shift_pre + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (shift_pre + j )) ”
.

Definition rotation_match_at_safety_wit_5 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ((( &( "idx" ) )) # Int  |-> (shift_pre + j ))
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (((shift_pre + j ) - m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((shift_pre + j ) - m_pre )) ”
.

Definition rotation_match_at_safety_wit_6 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ((( &( "idx" ) )) # Int  |-> (shift_pre + j ))
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (((shift_pre + j ) - m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((shift_pre + j ) - m_pre )) ”
.

Definition rotation_match_at_safety_wit_7 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= j)) (PreH16 : (j < m_pre)) (PreH17 : (0 <= idx)) (PreH18 : (idx < m_pre)) (PreH19 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH20 : (ok = 0)) (PreH21 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((pos_pre + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + j )) ”
.

Definition rotation_match_at_safety_wit_8 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= j)) (PreH16 : (j < m_pre)) (PreH17 : (0 <= idx)) (PreH18 : (idx < m_pre)) (PreH19 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH20 : (ok = 1)) (PreH21 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((pos_pre + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos_pre + j )) ”
.

Definition rotation_match_at_safety_wit_9 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "ok" ) )) # Int  |-> ok)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotation_match_at_safety_wit_10 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "idx" ) )) # Int  |-> idx)
  **  ((( &( "ok" ) )) # Int  |-> ok)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotation_match_at_safety_wit_11 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> 0)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition rotation_match_at_safety_wit_12 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> 0)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition rotation_match_at_safety_wit_13 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition rotation_match_at_safety_wit_14 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ok" ) )) # Int  |-> ok)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition rotation_match_at_entail_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre 0 1 a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) ,
  TT && emp 
|--
  “ (rotation_match_progress pos_pre shift_pre 0 1 a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) ,
  (rotation_match_progress pos_pre shift_pre 0 1 a_l b_l )
.

Definition rotation_match_at_entail_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_2_1 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < m_pre) ” 
  &&  “ (0 <= ((shift_pre + j ) - m_pre )) ” 
  &&  “ (((shift_pre + j ) - m_pre ) < m_pre) ” 
  &&  “ (((shift_pre + j ) - m_pre ) = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre j ok a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ (((shift_pre + j ) - m_pre ) = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_2_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (((shift_pre + j ) - m_pre ) = (rot_index (shift_pre) (j) (m_pre)))
.

Definition rotation_match_at_entail_wit_2_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_2_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_2_2 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < m_pre) ” 
  &&  “ (0 <= ((shift_pre + j ) - m_pre )) ” 
  &&  “ (((shift_pre + j ) - m_pre ) < m_pre) ” 
  &&  “ (((shift_pre + j ) - m_pre ) = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre j ok a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ (((shift_pre + j ) - m_pre ) = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_2_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (((shift_pre + j ) - m_pre ) = (rot_index (shift_pre) (j) (m_pre)))
.

Definition rotation_match_at_entail_wit_2_2_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_2_2_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) >= m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_2_3 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < m_pre) ” 
  &&  “ (0 <= (shift_pre + j )) ” 
  &&  “ ((shift_pre + j ) < m_pre) ” 
  &&  “ ((shift_pre + j ) = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre j ok a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ ((shift_pre + j ) = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_2_3_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ((shift_pre + j ) = (rot_index (shift_pre) (j) (m_pre)))
.

Definition rotation_match_at_entail_wit_2_3_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_2_3_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 1)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_2_4 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < m_pre) ” 
  &&  “ (0 <= (shift_pre + j )) ” 
  &&  “ ((shift_pre + j ) < m_pre) ” 
  &&  “ ((shift_pre + j ) = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre j ok a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ ((shift_pre + j ) = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_2_4_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ((shift_pre + j ) = (rot_index (shift_pre) (j) (m_pre)))
.

Definition rotation_match_at_entail_wit_2_4_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_2_4_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : ((shift_pre + j ) < m_pre)) (PreH2 : (j < m_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < INT_MAX)) (PreH5 : (0 < m_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= pos_pre)) (PreH14 : ((pos_pre + m_pre ) <= n_pre)) (PreH15 : (0 <= shift_pre)) (PreH16 : (shift_pre < m_pre)) (PreH17 : (0 <= j)) (PreH18 : (j <= m_pre)) (PreH19 : (ok = 0)) (PreH20 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_3_1 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre (j + 1 ) 0 a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_match_progress pos_pre shift_pre (j + 1 ) 0 a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_3_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (rotation_match_progress pos_pre shift_pre (j + 1 ) 0 a_l b_l )
.

Definition rotation_match_at_entail_wit_3_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_3_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_3_2 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m_pre) ” 
  &&  “ (0 = 0) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre (j + 1 ) 0 a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_match_progress pos_pre shift_pre (j + 1 ) 0 a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_3_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (rotation_match_progress pos_pre shift_pre (j + 1 ) 0 a_l b_l )
.

Definition rotation_match_at_entail_wit_3_2_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_3_2_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) <> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_3_3 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m_pre) ” 
  &&  “ (ok = 1) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre (j + 1 ) ok a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_match_progress pos_pre shift_pre (j + 1 ) 1 a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_3_3_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (rotation_match_progress pos_pre shift_pre (j + 1 ) 1 a_l b_l )
.

Definition rotation_match_at_entail_wit_3_3_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_3_3_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 1)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_3_4 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= m_pre) ” 
  &&  “ (ok = 0) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre (j + 1 ) ok a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_match_progress pos_pre shift_pre (j + 1 ) 0 a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_entail_wit_3_4_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (rotation_match_progress pos_pre shift_pre (j + 1 ) 0 a_l b_l )
.

Definition rotation_match_at_entail_wit_3_4_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_entail_wit_3_4_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : ((Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0) = (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (n_pre + 1 ))) (PreH3 : (0 <= (m_pre + 1 ))) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < INT_MAX)) (PreH6 : (0 < m_pre)) (PreH7 : (m_pre < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n_pre)) (PreH9 : ((Zlength (b_l)) = m_pre)) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= pos_pre)) (PreH15 : ((pos_pre + m_pre ) <= n_pre)) (PreH16 : (0 <= shift_pre)) (PreH17 : (shift_pre < m_pre)) (PreH18 : (0 <= j)) (PreH19 : (j < m_pre)) (PreH20 : (0 <= idx)) (PreH21 : (idx < m_pre)) (PreH22 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH23 : (ok = 0)) (PreH24 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_return_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 1)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (ok = 1) ” 
  &&  “ (rotation_match_at_spec pos_pre shift_pre a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 1)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_match_at_spec pos_pre shift_pre a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 1)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (rotation_match_at_spec pos_pre shift_pre a_l b_l )
.

Definition rotation_match_at_return_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 1)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_return_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 1)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_return_wit_2 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 0)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (ok = 0) ” 
  &&  “ ~((rotation_match_at_spec pos_pre shift_pre a_l b_l )) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 0)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  TT && emp 
|--
  “ ~((rotation_match_at_spec pos_pre shift_pre a_l b_l )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_match_at_return_wit_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 0)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  ~((rotation_match_at_spec pos_pre shift_pre a_l b_l ))
.

Definition rotation_match_at_return_wit_2_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 0)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_match_at_return_wit_2_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (ok: Z) (j: Z) (PreH1 : (j >= m_pre)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j <= m_pre)) (PreH18 : (ok = 0)) (PreH19 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_match_at_partial_solve_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= j)) (PreH16 : (j < m_pre)) (PreH17 : (0 <= idx)) (PreH18 : (idx < m_pre)) (PreH19 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH20 : (ok = 1)) (PreH21 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (m_pre + 1 )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < m_pre) ” 
  &&  “ (0 <= idx) ” 
  &&  “ (idx < m_pre) ” 
  &&  “ (idx = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre j ok a_l b_l ) ”
  &&  (((a_pre + ((pos_pre + j ) * sizeof(CHAR)))) # Char  |-> (Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i a_pre (pos_pre + j ) 0 (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
.

Definition rotation_match_at_partial_solve_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n_pre)) (PreH6 : ((Zlength (b_l)) = m_pre)) (PreH7 : (ascii_range a_l )) (PreH8 : (ascii_range b_l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH11 : (0 <= pos_pre)) (PreH12 : ((pos_pre + m_pre ) <= n_pre)) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= j)) (PreH16 : (j < m_pre)) (PreH17 : (0 <= idx)) (PreH18 : (idx < m_pre)) (PreH19 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH20 : (ok = 0)) (PreH21 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (m_pre + 1 )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < m_pre) ” 
  &&  “ (0 <= idx) ” 
  &&  “ (idx < m_pre) ” 
  &&  “ (idx = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre j ok a_l b_l ) ”
  &&  (((a_pre + ((pos_pre + j ) * sizeof(CHAR)))) # Char  |-> (Znth (pos_pre + j ) (app (a_l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i a_pre (pos_pre + j ) 0 (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
.

Definition rotation_match_at_partial_solve_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : (0 <= (m_pre + 1 ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j < m_pre)) (PreH18 : (0 <= idx)) (PreH19 : (idx < m_pre)) (PreH20 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH21 : (ok = 1)) (PreH22 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n_pre + 1 )) ” 
  &&  “ (0 <= (m_pre + 1 )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < m_pre) ” 
  &&  “ (0 <= idx) ” 
  &&  “ (idx < m_pre) ” 
  &&  “ (idx = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre j ok a_l b_l ) ”
  &&  (((b_pre + (idx * sizeof(CHAR)))) # Char  |-> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i b_pre idx 0 (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
.

Definition rotation_match_at_partial_solve_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (pos_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (j: Z) (idx: Z) (ok: Z) (PreH1 : (0 <= (m_pre + 1 ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH12 : (0 <= pos_pre)) (PreH13 : ((pos_pre + m_pre ) <= n_pre)) (PreH14 : (0 <= shift_pre)) (PreH15 : (shift_pre < m_pre)) (PreH16 : (0 <= j)) (PreH17 : (j < m_pre)) (PreH18 : (0 <= idx)) (PreH19 : (idx < m_pre)) (PreH20 : (idx = (rot_index (shift_pre) (j) (m_pre)))) (PreH21 : (ok = 0)) (PreH22 : (rotation_match_progress pos_pre shift_pre j ok a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n_pre + 1 )) ” 
  &&  “ (0 <= (m_pre + 1 )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= pos_pre) ” 
  &&  “ ((pos_pre + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < m_pre) ” 
  &&  “ (0 <= idx) ” 
  &&  “ (idx < m_pre) ” 
  &&  “ (idx = (rot_index (shift_pre) (j) (m_pre))) ” 
  &&  “ (ok = 0) ” 
  &&  “ (rotation_match_progress pos_pre shift_pre j ok a_l b_l ) ”
  &&  (((b_pre + (idx * sizeof(CHAR)))) # Char  |-> (Znth idx (app (b_l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i b_pre idx 0 (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
.

(*----- Function rotation_occurs_at_shift -----*)

Definition rotation_occurs_at_shift_safety_wit_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) ,
  ((( &( "found" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotation_occurs_at_shift_safety_wit_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) ,
  ((( &( "pos" ) )) # Int  |->_)
  **  ((( &( "found" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rotation_occurs_at_shift_safety_wit_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH16 : (found = 0)) (PreH17 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n_pre - m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - m_pre )) ”
.

Definition rotation_occurs_at_shift_safety_wit_4 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) (PreH14 : (0 <= pos)) (PreH15 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH16 : (found = 1)) (PreH17 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((n_pre - m_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - m_pre )) ”
.

Definition rotation_occurs_at_shift_safety_wit_5 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH5 : (pos <= (n_pre - m_pre ))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre < INT_MAX)) (PreH8 : (0 < m_pre)) (PreH9 : (m_pre <= n_pre)) (PreH10 : (m_pre < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n_pre)) (PreH12 : ((Zlength (b_l)) = m_pre)) (PreH13 : (ascii_range a_l )) (PreH14 : (ascii_range b_l )) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH16 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH17 : (0 <= shift_pre)) (PreH18 : (shift_pre < m_pre)) (PreH19 : (0 <= pos)) (PreH20 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH21 : (found = 1)) (PreH22 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotation_occurs_at_shift_safety_wit_6 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH3 : (retval = 0)) (PreH4 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH5 : (pos <= (n_pre - m_pre ))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre < INT_MAX)) (PreH8 : (0 < m_pre)) (PreH9 : (m_pre <= n_pre)) (PreH10 : (m_pre < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n_pre)) (PreH12 : ((Zlength (b_l)) = m_pre)) (PreH13 : (ascii_range a_l )) (PreH14 : (ascii_range b_l )) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH16 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH17 : (0 <= shift_pre)) (PreH18 : (shift_pre < m_pre)) (PreH19 : (0 <= pos)) (PreH20 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH21 : (found = 1)) (PreH22 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotation_occurs_at_shift_safety_wit_7 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH5 : (pos <= (n_pre - m_pre ))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre < INT_MAX)) (PreH8 : (0 < m_pre)) (PreH9 : (m_pre <= n_pre)) (PreH10 : (m_pre < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n_pre)) (PreH12 : ((Zlength (b_l)) = m_pre)) (PreH13 : (ascii_range a_l )) (PreH14 : (ascii_range b_l )) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH16 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH17 : (0 <= shift_pre)) (PreH18 : (shift_pre < m_pre)) (PreH19 : (0 <= pos)) (PreH20 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH21 : (found = 0)) (PreH22 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotation_occurs_at_shift_safety_wit_8 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH3 : (retval = 0)) (PreH4 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH5 : (pos <= (n_pre - m_pre ))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre < INT_MAX)) (PreH8 : (0 < m_pre)) (PreH9 : (m_pre <= n_pre)) (PreH10 : (m_pre < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n_pre)) (PreH12 : ((Zlength (b_l)) = m_pre)) (PreH13 : (ascii_range a_l )) (PreH14 : (ascii_range b_l )) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH16 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH17 : (0 <= shift_pre)) (PreH18 : (shift_pre < m_pre)) (PreH19 : (0 <= pos)) (PreH20 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH21 : (found = 0)) (PreH22 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotation_occurs_at_shift_safety_wit_9 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ False ”
.

Definition rotation_occurs_at_shift_safety_wit_10 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ False ”
.

Definition rotation_occurs_at_shift_safety_wit_11 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ False ”
.

Definition rotation_occurs_at_shift_safety_wit_12 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ False ”
.

Definition rotation_occurs_at_shift_safety_wit_13 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotation_occurs_at_shift_safety_wit_14 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rotation_occurs_at_shift_safety_wit_15 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> 1)
|--
  “ ((pos + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition rotation_occurs_at_shift_safety_wit_16 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> 1)
|--
  “ ((pos + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition rotation_occurs_at_shift_safety_wit_17 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ ((pos + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition rotation_occurs_at_shift_safety_wit_18 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ ((pos + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (pos + 1 )) ”
.

Definition rotation_occurs_at_shift_entail_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre <= n_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ((n_pre - m_pre ) + 1 )) ” 
  &&  “ (0 = 0) ” 
  &&  “ (rotation_shift_search shift_pre 0 0 a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) ,
  TT && emp 
|--
  “ (rotation_shift_search shift_pre 0 0 a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_occurs_at_shift_entail_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) ,
  (rotation_shift_search shift_pre 0 0 a_l b_l )
.

Definition rotation_occurs_at_shift_entail_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_occurs_at_shift_entail_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < INT_MAX)) (PreH3 : (0 < m_pre)) (PreH4 : (m_pre <= n_pre)) (PreH5 : (m_pre < (INT_MAX ÷ 2 ))) (PreH6 : ((Zlength (a_l)) = n_pre)) (PreH7 : ((Zlength (b_l)) = m_pre)) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH12 : (0 <= shift_pre)) (PreH13 : (shift_pre < m_pre)) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_occurs_at_shift_entail_wit_2_1 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre <= n_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= (pos + 1 )) ” 
  &&  “ ((pos + 1 ) <= ((n_pre - m_pre ) + 1 )) ” 
  &&  “ (1 = 1) ” 
  &&  “ (rotation_shift_search shift_pre (pos + 1 ) 1 a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_shift_search shift_pre (pos + 1 ) 1 a_l b_l ) ”
  &&  emp
).

Definition rotation_occurs_at_shift_entail_wit_2_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (rotation_shift_search shift_pre (pos + 1 ) 1 a_l b_l )
.

Definition rotation_occurs_at_shift_entail_wit_2_2 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre <= n_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= (pos + 1 )) ” 
  &&  “ ((pos + 1 ) <= ((n_pre - m_pre ) + 1 )) ” 
  &&  “ (1 = 1) ” 
  &&  “ (rotation_shift_search shift_pre (pos + 1 ) 1 a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_shift_search shift_pre (pos + 1 ) 1 a_l b_l ) ”
  &&  emp
).

Definition rotation_occurs_at_shift_entail_wit_2_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_match_at_spec pos shift_pre a_l b_l )) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (rotation_shift_search shift_pre (pos + 1 ) 1 a_l b_l )
.

Definition rotation_occurs_at_shift_entail_wit_2_3 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre <= n_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= (pos + 1 )) ” 
  &&  “ ((pos + 1 ) <= ((n_pre - m_pre ) + 1 )) ” 
  &&  “ (found = 1) ” 
  &&  “ (rotation_shift_search shift_pre (pos + 1 ) found a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_shift_search shift_pre (pos + 1 ) 1 a_l b_l ) ”
  &&  emp
).

Definition rotation_occurs_at_shift_entail_wit_2_3_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 1)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (rotation_shift_search shift_pre (pos + 1 ) 1 a_l b_l )
.

Definition rotation_occurs_at_shift_entail_wit_2_4 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre <= n_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= (pos + 1 )) ” 
  &&  “ ((pos + 1 ) <= ((n_pre - m_pre ) + 1 )) ” 
  &&  “ (found = 0) ” 
  &&  “ (rotation_shift_search shift_pre (pos + 1 ) found a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_shift_search shift_pre (pos + 1 ) 0 a_l b_l ) ”
  &&  emp
).

Definition rotation_occurs_at_shift_entail_wit_2_4_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_match_at_spec pos shift_pre a_l b_l ))) (PreH6 : (pos <= (n_pre - m_pre ))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre < INT_MAX)) (PreH9 : (0 < m_pre)) (PreH10 : (m_pre <= n_pre)) (PreH11 : (m_pre < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n_pre)) (PreH13 : ((Zlength (b_l)) = m_pre)) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift_pre)) (PreH19 : (shift_pre < m_pre)) (PreH20 : (0 <= pos)) (PreH21 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH22 : (found = 0)) (PreH23 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (rotation_shift_search shift_pre (pos + 1 ) 0 a_l b_l )
.

Definition rotation_occurs_at_shift_return_wit_1 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 1)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (found = 1) ” 
  &&  “ (rotation_shift_has_match shift_pre a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 1)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_shift_has_match shift_pre a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_occurs_at_shift_return_wit_1_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 1)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (rotation_shift_has_match shift_pre a_l b_l )
.

Definition rotation_occurs_at_shift_return_wit_1_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 1)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_occurs_at_shift_return_wit_1_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 1)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_occurs_at_shift_return_wit_2 := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 0)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (found = 0) ” 
  &&  “ ~((rotation_shift_has_match shift_pre a_l b_l )) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 0)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  TT && emp 
|--
  “ ~((rotation_shift_has_match shift_pre a_l b_l )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition rotation_occurs_at_shift_return_wit_2_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 0)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ~((rotation_shift_has_match shift_pre a_l b_l ))
.

Definition rotation_occurs_at_shift_return_wit_2_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 0)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition rotation_occurs_at_shift_return_wit_2_split_goal_3 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos > (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 0)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition rotation_occurs_at_shift_partial_solve_wit_1_pure := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos <= (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 1)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ (0 <= pos) ” 
  &&  “ ((pos + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (m_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (shift_pre <= INT_MAX)) (PreH6 : (found >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (m_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : (shift_pre >= INT_MIN)) (PreH11 : (0 <= (m_pre + 1 ))) (PreH12 : (0 <= (n_pre + 1 ))) (PreH13 : (pos <= (n_pre - m_pre ))) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre < INT_MAX)) (PreH16 : (0 < m_pre)) (PreH17 : (m_pre <= n_pre)) (PreH18 : (m_pre < (INT_MAX ÷ 2 ))) (PreH19 : ((Zlength (a_l)) = n_pre)) (PreH20 : ((Zlength (b_l)) = m_pre)) (PreH21 : (ascii_range a_l )) (PreH22 : (ascii_range b_l )) (PreH23 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH25 : (0 <= shift_pre)) (PreH26 : (shift_pre < m_pre)) (PreH27 : (0 <= pos)) (PreH28 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH29 : (found = 1)) (PreH30 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ”
).

Definition rotation_occurs_at_shift_partial_solve_wit_1_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (m_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (shift_pre <= INT_MAX)) (PreH6 : (found >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (m_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : (shift_pre >= INT_MIN)) (PreH11 : (0 <= (m_pre + 1 ))) (PreH12 : (0 <= (n_pre + 1 ))) (PreH13 : (pos <= (n_pre - m_pre ))) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre < INT_MAX)) (PreH16 : (0 < m_pre)) (PreH17 : (m_pre <= n_pre)) (PreH18 : (m_pre < (INT_MAX ÷ 2 ))) (PreH19 : ((Zlength (a_l)) = n_pre)) (PreH20 : ((Zlength (b_l)) = m_pre)) (PreH21 : (ascii_range a_l )) (PreH22 : (ascii_range b_l )) (PreH23 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH25 : (0 <= shift_pre)) (PreH26 : (shift_pre < m_pre)) (PreH27 : (0 <= pos)) (PreH28 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH29 : (found = 1)) (PreH30 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
.

Definition rotation_occurs_at_shift_partial_solve_wit_1_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (m_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (shift_pre <= INT_MAX)) (PreH6 : (found >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (m_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : (shift_pre >= INT_MIN)) (PreH11 : (0 <= (m_pre + 1 ))) (PreH12 : (0 <= (n_pre + 1 ))) (PreH13 : (pos <= (n_pre - m_pre ))) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre < INT_MAX)) (PreH16 : (0 < m_pre)) (PreH17 : (m_pre <= n_pre)) (PreH18 : (m_pre < (INT_MAX ÷ 2 ))) (PreH19 : ((Zlength (a_l)) = n_pre)) (PreH20 : ((Zlength (b_l)) = m_pre)) (PreH21 : (ascii_range a_l )) (PreH22 : (ascii_range b_l )) (PreH23 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH25 : (0 <= shift_pre)) (PreH26 : (shift_pre < m_pre)) (PreH27 : (0 <= pos)) (PreH28 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH29 : (found = 1)) (PreH30 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ”
.

Definition rotation_occurs_at_shift_partial_solve_wit_1_aux := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos <= (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 1)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ (0 <= pos) ” 
  &&  “ ((pos + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ (pos <= (n_pre - m_pre )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre <= n_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= pos) ” 
  &&  “ (pos <= ((n_pre - m_pre ) + 1 )) ” 
  &&  “ (found = 1) ” 
  &&  “ (rotation_shift_search shift_pre pos found a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
.

Definition rotation_occurs_at_shift_partial_solve_wit_1 := rotation_occurs_at_shift_partial_solve_wit_1_pure -> rotation_occurs_at_shift_partial_solve_wit_1_aux.

Definition rotation_occurs_at_shift_partial_solve_wit_2_pure := 
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos <= (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 0)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ (0 <= pos) ” 
  &&  “ ((pos + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
) \/
(
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (m_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (shift_pre <= INT_MAX)) (PreH6 : (found >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (m_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : (shift_pre >= INT_MIN)) (PreH11 : (0 <= (m_pre + 1 ))) (PreH12 : (0 <= (n_pre + 1 ))) (PreH13 : (pos <= (n_pre - m_pre ))) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre < INT_MAX)) (PreH16 : (0 < m_pre)) (PreH17 : (m_pre <= n_pre)) (PreH18 : (m_pre < (INT_MAX ÷ 2 ))) (PreH19 : ((Zlength (a_l)) = n_pre)) (PreH20 : ((Zlength (b_l)) = m_pre)) (PreH21 : (ascii_range a_l )) (PreH22 : (ascii_range b_l )) (PreH23 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH25 : (0 <= shift_pre)) (PreH26 : (shift_pre < m_pre)) (PreH27 : (0 <= pos)) (PreH28 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH29 : (found = 0)) (PreH30 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ”
).

Definition rotation_occurs_at_shift_partial_solve_wit_2_pure_split_goal_1 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (m_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (shift_pre <= INT_MAX)) (PreH6 : (found >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (m_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : (shift_pre >= INT_MIN)) (PreH11 : (0 <= (m_pre + 1 ))) (PreH12 : (0 <= (n_pre + 1 ))) (PreH13 : (pos <= (n_pre - m_pre ))) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre < INT_MAX)) (PreH16 : (0 < m_pre)) (PreH17 : (m_pre <= n_pre)) (PreH18 : (m_pre < (INT_MAX ÷ 2 ))) (PreH19 : ((Zlength (a_l)) = n_pre)) (PreH20 : ((Zlength (b_l)) = m_pre)) (PreH21 : (ascii_range a_l )) (PreH22 : (ascii_range b_l )) (PreH23 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH25 : (0 <= shift_pre)) (PreH26 : (shift_pre < m_pre)) (PreH27 : (0 <= pos)) (PreH28 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH29 : (found = 0)) (PreH30 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
.

Definition rotation_occurs_at_shift_partial_solve_wit_2_pure_split_goal_2 := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (pos <= INT_MAX)) (PreH3 : (m_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : (shift_pre <= INT_MAX)) (PreH6 : (found >= INT_MIN)) (PreH7 : (pos >= INT_MIN)) (PreH8 : (m_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : (shift_pre >= INT_MIN)) (PreH11 : (0 <= (m_pre + 1 ))) (PreH12 : (0 <= (n_pre + 1 ))) (PreH13 : (pos <= (n_pre - m_pre ))) (PreH14 : (0 <= n_pre)) (PreH15 : (n_pre < INT_MAX)) (PreH16 : (0 < m_pre)) (PreH17 : (m_pre <= n_pre)) (PreH18 : (m_pre < (INT_MAX ÷ 2 ))) (PreH19 : ((Zlength (a_l)) = n_pre)) (PreH20 : ((Zlength (b_l)) = m_pre)) (PreH21 : (ascii_range a_l )) (PreH22 : (ascii_range b_l )) (PreH23 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH24 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH25 : (0 <= shift_pre)) (PreH26 : (shift_pre < m_pre)) (PreH27 : (0 <= pos)) (PreH28 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH29 : (found = 0)) (PreH30 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "shift" ) )) # Int  |-> shift_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "m" ) )) # Int  |-> m_pre)
  **  ((( &( "pos" ) )) # Int  |-> pos)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ”
.

Definition rotation_occurs_at_shift_partial_solve_wit_2_aux := 
forall (m_pre: Z) (n_pre: Z) (shift_pre: Z) (b_pre: Z) (a_pre: Z) (b_l: (@list Z)) (a_l: (@list Z)) (found: Z) (pos: Z) (PreH1 : (pos <= (n_pre - m_pre ))) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < INT_MAX)) (PreH4 : (0 < m_pre)) (PreH5 : (m_pre <= n_pre)) (PreH6 : (m_pre < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n_pre)) (PreH8 : ((Zlength (b_l)) = m_pre)) (PreH9 : (ascii_range a_l )) (PreH10 : (ascii_range b_l )) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH12 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH13 : (0 <= shift_pre)) (PreH14 : (shift_pre < m_pre)) (PreH15 : (0 <= pos)) (PreH16 : (pos <= ((n_pre - m_pre ) + 1 ))) (PreH17 : (found = 0)) (PreH18 : (rotation_shift_search shift_pre pos found a_l b_l )) ,
  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ (0 <= pos) ” 
  &&  “ ((pos + m_pre ) <= n_pre) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m_pre)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ (pos <= (n_pre - m_pre )) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (0 < m_pre) ” 
  &&  “ (m_pre <= n_pre) ” 
  &&  “ (m_pre < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n_pre) ” 
  &&  “ ((Zlength (b_l)) = m_pre) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m_pre)) -> ((Znth (k_4) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift_pre) ” 
  &&  “ (shift_pre < m_pre) ” 
  &&  “ (0 <= pos) ” 
  &&  “ (pos <= ((n_pre - m_pre ) + 1 )) ” 
  &&  “ (found = 0) ” 
  &&  “ (rotation_shift_search shift_pre pos found a_l b_l ) ”
  &&  (CharArray.full a_pre (n_pre + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m_pre + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
.

Definition rotation_occurs_at_shift_partial_solve_wit_2 := rotation_occurs_at_shift_partial_solve_wit_2_pure -> rotation_occurs_at_shift_partial_solve_wit_2_aux.

(*----- Function p154_cycpattern_check -----*)

Definition p154_cycpattern_check_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = m)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0))) (PreH3 : (0 <= (n + 1 ))) (PreH4 : (retval = n)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH6 : (0 <= (m + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= m)) (PreH10 : (m < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n)) (PreH12 : ((Zlength (b_l)) = m)) (PreH13 : (problem_154_pre a_l b_l )) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p154_cycpattern_check_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = m)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0))) (PreH4 : (0 <= (n + 1 ))) (PreH5 : (retval = n)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH7 : (0 <= (m + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= m)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p154_cycpattern_check_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <= retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  ((( &( "found" ) )) # Int  |->_)
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p154_cycpattern_check_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <= retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  ((( &( "shift" ) )) # Int  |->_)
  **  ((( &( "found" ) )) # Int  |-> 0)
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p154_cycpattern_check_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (rotation_shift_has_match shift a_l b_l )) (PreH5 : (shift < m)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 < m)) (PreH9 : (m <= n)) (PreH10 : (m < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n)) (PreH12 : ((Zlength (b_l)) = m)) (PreH13 : (problem_154_pre a_l b_l )) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift)) (PreH19 : (shift <= m)) (PreH20 : (found = 1)) (PreH21 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH3 : (retval = 0)) (PreH4 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH5 : (shift < m)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 < m)) (PreH9 : (m <= n)) (PreH10 : (m < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n)) (PreH12 : ((Zlength (b_l)) = m)) (PreH13 : (problem_154_pre a_l b_l )) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift)) (PreH19 : (shift <= m)) (PreH20 : (found = 1)) (PreH21 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH3 : (retval = 1)) (PreH4 : (rotation_shift_has_match shift a_l b_l )) (PreH5 : (shift < m)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 < m)) (PreH9 : (m <= n)) (PreH10 : (m < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n)) (PreH12 : ((Zlength (b_l)) = m)) (PreH13 : (problem_154_pre a_l b_l )) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift)) (PreH19 : (shift <= m)) (PreH20 : (found = 0)) (PreH21 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH3 : (retval = 0)) (PreH4 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH5 : (shift < m)) (PreH6 : (0 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (0 < m)) (PreH9 : (m <= n)) (PreH10 : (m < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n)) (PreH12 : ((Zlength (b_l)) = m)) (PreH13 : (problem_154_pre a_l b_l )) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH18 : (0 <= shift)) (PreH19 : (shift <= m)) (PreH20 : (found = 0)) (PreH21 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_10 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_11 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_12 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_13 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ False ”
.

Definition p154_cycpattern_check_safety_wit_14 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_15 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p154_cycpattern_check_safety_wit_16 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> 1)
|--
  “ ((shift + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (shift + 1 )) ”
.

Definition p154_cycpattern_check_safety_wit_17 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> 1)
|--
  “ ((shift + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (shift + 1 )) ”
.

Definition p154_cycpattern_check_safety_wit_18 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ ((shift + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (shift + 1 )) ”
.

Definition p154_cycpattern_check_safety_wit_19 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
|--
  “ ((shift + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (shift + 1 )) ”
.

Definition p154_cycpattern_check_entail_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <= retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "m0" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= m) ” 
  &&  “ (0 = 0) ” 
  &&  “ (rotation_any_search 0 0 a_l b_l ) ”
  &&  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <= retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (rotation_any_search 0 0 a_l b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition p154_cycpattern_check_entail_wit_1_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <= retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  (rotation_any_search 0 0 a_l b_l )
.

Definition p154_cycpattern_check_entail_wit_1_split_goal_2 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <= retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition p154_cycpattern_check_entail_wit_1_split_goal_3 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <= retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition p154_cycpattern_check_entail_wit_2_1 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ (1 = 1) ” 
  &&  “ (rotation_any_search (shift + 1 ) 1 a_l b_l ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_any_search (shift + 1 ) 1 a_l b_l ) ”
  &&  emp
).

Definition p154_cycpattern_check_entail_wit_2_1_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (rotation_any_search (shift + 1 ) 1 a_l b_l )
.

Definition p154_cycpattern_check_entail_wit_2_2 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ (1 = 1) ” 
  &&  “ (rotation_any_search (shift + 1 ) 1 a_l b_l ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_any_search (shift + 1 ) 1 a_l b_l ) ”
  &&  emp
).

Definition p154_cycpattern_check_entail_wit_2_2_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 1)) (PreH5 : (rotation_shift_has_match shift a_l b_l )) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (rotation_any_search (shift + 1 ) 1 a_l b_l )
.

Definition p154_cycpattern_check_entail_wit_2_3 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ (found = 1) ” 
  &&  “ (rotation_any_search (shift + 1 ) found a_l b_l ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_any_search (shift + 1 ) 1 a_l b_l ) ”
  &&  emp
).

Definition p154_cycpattern_check_entail_wit_2_3_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 1)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (rotation_any_search (shift + 1 ) 1 a_l b_l )
.

Definition p154_cycpattern_check_entail_wit_2_4 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= (shift + 1 )) ” 
  &&  “ ((shift + 1 ) <= m) ” 
  &&  “ (found = 0) ” 
  &&  “ (rotation_any_search (shift + 1 ) found a_l b_l ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  TT && emp 
|--
  “ (rotation_any_search (shift + 1 ) 0 a_l b_l ) ”
  &&  emp
).

Definition p154_cycpattern_check_entail_wit_2_4_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH3 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH4 : (retval = 0)) (PreH5 : ~((rotation_shift_has_match shift a_l b_l ))) (PreH6 : (shift < m)) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 < m)) (PreH10 : (m <= n)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))) (PreH19 : (0 <= shift)) (PreH20 : (shift <= m)) (PreH21 : (found = 0)) (PreH22 : (rotation_any_search shift found a_l b_l )) ,
  (rotation_any_search (shift + 1 ) 0 a_l b_l )
.

Definition p154_cycpattern_check_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 1)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (found = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (problem_154_spec a_l b_l found ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 1)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  TT && emp 
|--
  “ (problem_154_spec a_l b_l 1 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition p154_cycpattern_check_return_wit_1_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 1)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  (problem_154_spec a_l b_l 1 )
.

Definition p154_cycpattern_check_return_wit_1_split_goal_2 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 1)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition p154_cycpattern_check_return_wit_1_split_goal_3 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 1)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition p154_cycpattern_check_return_wit_2 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 0)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (found = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (problem_154_spec a_l b_l found ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 0)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  TT && emp 
|--
  “ (problem_154_spec a_l b_l 0 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition p154_cycpattern_check_return_wit_2_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 0)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  (problem_154_spec a_l b_l 0 )
.

Definition p154_cycpattern_check_return_wit_2_split_goal_2 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 0)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition p154_cycpattern_check_return_wit_2_split_goal_3 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift >= m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 0)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition p154_cycpattern_check_return_wit_3 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (problem_154_spec a_l b_l 0 ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_154_spec a_l b_l 0 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition p154_cycpattern_check_return_wit_3_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  (problem_154_spec a_l b_l 0 )
.

Definition p154_cycpattern_check_return_wit_3_split_goal_2 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition p154_cycpattern_check_return_wit_3_split_goal_3 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 > retval)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval_2 = m)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH5 : (0 <= (n + 1 ))) (PreH6 : (retval = n)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH8 : (0 <= (m + 1 ))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= m)) (PreH12 : (m < (INT_MAX ÷ 2 ))) (PreH13 : ((Zlength (a_l)) = n)) (PreH14 : ((Zlength (b_l)) = m)) (PreH15 : (problem_154_pre a_l b_l )) (PreH16 : (ascii_range a_l )) (PreH17 : (ascii_range b_l )) (PreH18 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH19 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition p154_cycpattern_check_return_wit_4 := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = m)) (PreH3 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH4 : (0 <= (n + 1 ))) (PreH5 : (retval = n)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH7 : (0 <= (m + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= m)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ (problem_154_spec a_l b_l 1 ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = m)) (PreH3 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH4 : (0 <= (n + 1 ))) (PreH5 : (retval = n)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH7 : (0 <= (m + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= m)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_154_spec a_l b_l 1 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
  &&  emp
).

Definition p154_cycpattern_check_return_wit_4_split_goal_1 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = m)) (PreH3 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH4 : (0 <= (n + 1 ))) (PreH5 : (retval = n)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH7 : (0 <= (m + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= m)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  (problem_154_spec a_l b_l 1 )
.

Definition p154_cycpattern_check_return_wit_4_split_goal_2 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = m)) (PreH3 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH4 : (0 <= (n + 1 ))) (PreH5 : (retval = n)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH7 : (0 <= (m + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= m)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0))
.

Definition p154_cycpattern_check_return_wit_4_split_goal_3 := 
forall (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = 0)) (PreH2 : (retval_2 = m)) (PreH3 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) (PreH4 : (0 <= (n + 1 ))) (PreH5 : (retval = n)) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH7 : (0 <= (m + 1 ))) (PreH8 : (0 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= m)) (PreH11 : (m < (INT_MAX ÷ 2 ))) (PreH12 : ((Zlength (a_l)) = n)) (PreH13 : ((Zlength (b_l)) = m)) (PreH14 : (problem_154_pre a_l b_l )) (PreH15 : (ascii_range a_l )) (PreH16 : (ascii_range b_l )) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((Znth (k_4) (a_l) (0)) <> 0))) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < m)) -> ((Znth (k_5) (b_l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0))
.

Definition p154_cycpattern_check_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (0 <= m)) (PreH4 : (m < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n)) (PreH6 : ((Zlength (b_l)) = m)) (PreH7 : (problem_154_pre a_l b_l )) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  ((( &( "n0" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (PreH1 : (0 <= (m + 1 ))) (PreH2 : (0 <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= m)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  ((( &( "n0" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
).

Definition p154_cycpattern_check_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (PreH1 : (0 <= (m + 1 ))) (PreH2 : (0 <= (n + 1 ))) (PreH3 : (0 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (0 <= m)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  ((( &( "n0" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (PreH1 : (0 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (0 <= m)) (PreH4 : (m < (INT_MAX ÷ 2 ))) (PreH5 : ((Zlength (a_l)) = n)) (PreH6 : ((Zlength (b_l)) = m)) (PreH7 : (problem_154_pre a_l b_l )) (PreH8 : (ascii_range a_l )) (PreH9 : (ascii_range b_l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH11 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0))) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < m)) -> ((Znth (k_3) (b_l) (0)) <> 0)) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
.

Definition p154_cycpattern_check_partial_solve_wit_1 := p154_cycpattern_check_partial_solve_wit_1_pure -> p154_cycpattern_check_partial_solve_wit_1_aux.

Definition p154_cycpattern_check_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (PreH1 : (retval = n)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH3 : (0 <= (m + 1 ))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= m)) (PreH7 : (m < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n)) (PreH9 : ((Zlength (b_l)) = m)) (PreH10 : (problem_154_pre a_l b_l )) (PreH11 : (ascii_range a_l )) (PreH12 : (ascii_range b_l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) ,
  ((( &( "m0" ) )) # Int  |->_)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0)) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (0 <= (n + 1 ))) (PreH4 : (retval = n)) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH6 : (0 <= (m + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= m)) (PreH10 : (m < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n)) (PreH12 : ((Zlength (b_l)) = m)) (PreH13 : (problem_154_pre a_l b_l )) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) ,
  ((( &( "m0" ) )) # Int  |->_)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0)) ”
).

Definition p154_cycpattern_check_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (0 <= (n + 1 ))) (PreH4 : (retval = n)) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH6 : (0 <= (m + 1 ))) (PreH7 : (0 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (0 <= m)) (PreH10 : (m < (INT_MAX ÷ 2 ))) (PreH11 : ((Zlength (a_l)) = n)) (PreH12 : ((Zlength (b_l)) = m)) (PreH13 : (problem_154_pre a_l b_l )) (PreH14 : (ascii_range a_l )) (PreH15 : (ascii_range b_l )) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH17 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) ,
  ((( &( "m0" ) )) # Int  |->_)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n0" ) )) # Int  |-> retval)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (retval: Z) (PreH1 : (retval = n)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0))) (PreH3 : (0 <= (m + 1 ))) (PreH4 : (0 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (0 <= m)) (PreH7 : (m < (INT_MAX ÷ 2 ))) (PreH8 : ((Zlength (a_l)) = n)) (PreH9 : ((Zlength (b_l)) = m)) (PreH10 : (problem_154_pre a_l b_l )) (PreH11 : (ascii_range a_l )) (PreH12 : (ascii_range b_l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= m) ” 
  &&  “ (m < INT_MAX) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < m)) -> ((Znth (k) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (a_l) (0)) <> 0)) ” 
  &&  “ (0 <= (m + 1 )) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= m) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
.

Definition p154_cycpattern_check_partial_solve_wit_2 := p154_cycpattern_check_partial_solve_wit_2_pure -> p154_cycpattern_check_partial_solve_wit_2_aux.

Definition p154_cycpattern_check_partial_solve_wit_3_pure := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift < m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 1)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift < m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (shift <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (found >= INT_MIN)) (PreH6 : (shift >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (0 <= (m + 1 ))) (PreH10 : (0 <= (n + 1 ))) (PreH11 : (shift < m)) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 < m)) (PreH15 : (m <= n)) (PreH16 : (m < (INT_MAX ÷ 2 ))) (PreH17 : ((Zlength (a_l)) = n)) (PreH18 : ((Zlength (b_l)) = m)) (PreH19 : (problem_154_pre a_l b_l )) (PreH20 : (ascii_range a_l )) (PreH21 : (ascii_range b_l )) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH24 : (0 <= shift)) (PreH25 : (shift <= m)) (PreH26 : (found = 1)) (PreH27 : (rotation_any_search shift found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ”
).

Definition p154_cycpattern_check_partial_solve_wit_3_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (shift <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (found >= INT_MIN)) (PreH6 : (shift >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (0 <= (m + 1 ))) (PreH10 : (0 <= (n + 1 ))) (PreH11 : (shift < m)) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 < m)) (PreH15 : (m <= n)) (PreH16 : (m < (INT_MAX ÷ 2 ))) (PreH17 : ((Zlength (a_l)) = n)) (PreH18 : ((Zlength (b_l)) = m)) (PreH19 : (problem_154_pre a_l b_l )) (PreH20 : (ascii_range a_l )) (PreH21 : (ascii_range b_l )) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH24 : (0 <= shift)) (PreH25 : (shift <= m)) (PreH26 : (found = 1)) (PreH27 : (rotation_any_search shift found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_3_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (shift <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (found >= INT_MIN)) (PreH6 : (shift >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (0 <= (m + 1 ))) (PreH10 : (0 <= (n + 1 ))) (PreH11 : (shift < m)) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 < m)) (PreH15 : (m <= n)) (PreH16 : (m < (INT_MAX ÷ 2 ))) (PreH17 : ((Zlength (a_l)) = n)) (PreH18 : ((Zlength (b_l)) = m)) (PreH19 : (problem_154_pre a_l b_l )) (PreH20 : (ascii_range a_l )) (PreH21 : (ascii_range b_l )) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH24 : (0 <= shift)) (PreH25 : (shift <= m)) (PreH26 : (found = 1)) (PreH27 : (rotation_any_search shift found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift < m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 1)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift < m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ (found = 1) ” 
  &&  “ (rotation_any_search shift found a_l b_l ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
.

Definition p154_cycpattern_check_partial_solve_wit_3 := p154_cycpattern_check_partial_solve_wit_3_pure -> p154_cycpattern_check_partial_solve_wit_3_aux.

Definition p154_cycpattern_check_partial_solve_wit_4_pure := 
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift < m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 0)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift < m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (shift <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (found >= INT_MIN)) (PreH6 : (shift >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (0 <= (m + 1 ))) (PreH10 : (0 <= (n + 1 ))) (PreH11 : (shift < m)) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 < m)) (PreH15 : (m <= n)) (PreH16 : (m < (INT_MAX ÷ 2 ))) (PreH17 : ((Zlength (a_l)) = n)) (PreH18 : ((Zlength (b_l)) = m)) (PreH19 : (problem_154_pre a_l b_l )) (PreH20 : (ascii_range a_l )) (PreH21 : (ascii_range b_l )) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH24 : (0 <= shift)) (PreH25 : (shift <= m)) (PreH26 : (found = 0)) (PreH27 : (rotation_any_search shift found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ”
).

Definition p154_cycpattern_check_partial_solve_wit_4_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (shift <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (found >= INT_MIN)) (PreH6 : (shift >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (0 <= (m + 1 ))) (PreH10 : (0 <= (n + 1 ))) (PreH11 : (shift < m)) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 < m)) (PreH15 : (m <= n)) (PreH16 : (m < (INT_MAX ÷ 2 ))) (PreH17 : ((Zlength (a_l)) = n)) (PreH18 : ((Zlength (b_l)) = m)) (PreH19 : (problem_154_pre a_l b_l )) (PreH20 : (ascii_range a_l )) (PreH21 : (ascii_range b_l )) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH24 : (0 <= shift)) (PreH25 : (shift <= m)) (PreH26 : (found = 0)) (PreH27 : (rotation_any_search shift found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_4_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (found <= INT_MAX)) (PreH2 : (shift <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (found >= INT_MIN)) (PreH6 : (shift >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (0 <= (m + 1 ))) (PreH10 : (0 <= (n + 1 ))) (PreH11 : (shift < m)) (PreH12 : (0 <= n)) (PreH13 : (n < INT_MAX)) (PreH14 : (0 < m)) (PreH15 : (m <= n)) (PreH16 : (m < (INT_MAX ÷ 2 ))) (PreH17 : ((Zlength (a_l)) = n)) (PreH18 : ((Zlength (b_l)) = m)) (PreH19 : (problem_154_pre a_l b_l )) (PreH20 : (ascii_range a_l )) (PreH21 : (ascii_range b_l )) (PreH22 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH24 : (0 <= shift)) (PreH25 : (shift <= m)) (PreH26 : (found = 0)) (PreH27 : (rotation_any_search shift found a_l b_l )) ,
  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n0" ) )) # Int  |-> n)
  **  ((( &( "m0" ) )) # Int  |-> m)
  **  ((( &( "shift" ) )) # Int  |-> shift)
  **  ((( &( "found" ) )) # Int  |-> found)
  **  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ”
.

Definition p154_cycpattern_check_partial_solve_wit_4_aux := 
forall (b_pre: Z) (a_pre: Z) (m: Z) (b_l: (@list Z)) (n: Z) (a_l: (@list Z)) (found: Z) (shift: Z) (PreH1 : (shift < m)) (PreH2 : (0 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (0 < m)) (PreH5 : (m <= n)) (PreH6 : (m < (INT_MAX ÷ 2 ))) (PreH7 : ((Zlength (a_l)) = n)) (PreH8 : ((Zlength (b_l)) = m)) (PreH9 : (problem_154_pre a_l b_l )) (PreH10 : (ascii_range a_l )) (PreH11 : (ascii_range b_l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0))) (PreH14 : (0 <= shift)) (PreH15 : (shift <= m)) (PreH16 : (found = 0)) (PreH17 : (rotation_any_search shift found a_l b_l )) ,
  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift < m) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m)) -> ((Znth (k_2) (b_l) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (a_l) (0)) <> 0)) ” 
  &&  “ (shift < m) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 < m) ” 
  &&  “ (m <= n) ” 
  &&  “ (m < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (a_l)) = n) ” 
  &&  “ ((Zlength (b_l)) = m) ” 
  &&  “ (problem_154_pre a_l b_l ) ” 
  &&  “ (ascii_range a_l ) ” 
  &&  “ (ascii_range b_l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (a_l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < m)) -> ((Znth (k_4) (b_l) (0)) <> 0)) ” 
  &&  “ (0 <= shift) ” 
  &&  “ (shift <= m) ” 
  &&  “ (found = 0) ” 
  &&  “ (rotation_any_search shift found a_l b_l ) ”
  &&  (CharArray.full a_pre (n + 1 ) (app (a_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (m + 1 ) (app (b_l) ((cons (0) ((@nil Z))))) )
.

Definition p154_cycpattern_check_partial_solve_wit_4 := p154_cycpattern_check_partial_solve_wit_4_pure -> p154_cycpattern_check_partial_solve_wit_4_aux.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_rotation_match_at_safety_wit_1 : rotation_match_at_safety_wit_1.
Axiom proof_of_rotation_match_at_safety_wit_2 : rotation_match_at_safety_wit_2.
Axiom proof_of_rotation_match_at_safety_wit_3 : rotation_match_at_safety_wit_3.
Axiom proof_of_rotation_match_at_safety_wit_4 : rotation_match_at_safety_wit_4.
Axiom proof_of_rotation_match_at_safety_wit_5 : rotation_match_at_safety_wit_5.
Axiom proof_of_rotation_match_at_safety_wit_6 : rotation_match_at_safety_wit_6.
Axiom proof_of_rotation_match_at_safety_wit_7 : rotation_match_at_safety_wit_7.
Axiom proof_of_rotation_match_at_safety_wit_8 : rotation_match_at_safety_wit_8.
Axiom proof_of_rotation_match_at_safety_wit_9 : rotation_match_at_safety_wit_9.
Axiom proof_of_rotation_match_at_safety_wit_10 : rotation_match_at_safety_wit_10.
Axiom proof_of_rotation_match_at_safety_wit_11 : rotation_match_at_safety_wit_11.
Axiom proof_of_rotation_match_at_safety_wit_12 : rotation_match_at_safety_wit_12.
Axiom proof_of_rotation_match_at_safety_wit_13 : rotation_match_at_safety_wit_13.
Axiom proof_of_rotation_match_at_safety_wit_14 : rotation_match_at_safety_wit_14.
Axiom proof_of_rotation_match_at_entail_wit_1 : rotation_match_at_entail_wit_1.
Axiom proof_of_rotation_match_at_entail_wit_2_1 : rotation_match_at_entail_wit_2_1.
Axiom proof_of_rotation_match_at_entail_wit_2_2 : rotation_match_at_entail_wit_2_2.
Axiom proof_of_rotation_match_at_entail_wit_2_3 : rotation_match_at_entail_wit_2_3.
Axiom proof_of_rotation_match_at_entail_wit_2_4 : rotation_match_at_entail_wit_2_4.
Axiom proof_of_rotation_match_at_entail_wit_3_1 : rotation_match_at_entail_wit_3_1.
Axiom proof_of_rotation_match_at_entail_wit_3_2 : rotation_match_at_entail_wit_3_2.
Axiom proof_of_rotation_match_at_entail_wit_3_3 : rotation_match_at_entail_wit_3_3.
Axiom proof_of_rotation_match_at_entail_wit_3_4 : rotation_match_at_entail_wit_3_4.
Axiom proof_of_rotation_match_at_return_wit_1 : rotation_match_at_return_wit_1.
Axiom proof_of_rotation_match_at_return_wit_2 : rotation_match_at_return_wit_2.
Axiom proof_of_rotation_match_at_partial_solve_wit_1 : rotation_match_at_partial_solve_wit_1.
Axiom proof_of_rotation_match_at_partial_solve_wit_2 : rotation_match_at_partial_solve_wit_2.
Axiom proof_of_rotation_match_at_partial_solve_wit_3 : rotation_match_at_partial_solve_wit_3.
Axiom proof_of_rotation_match_at_partial_solve_wit_4 : rotation_match_at_partial_solve_wit_4.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_1 : rotation_occurs_at_shift_safety_wit_1.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_2 : rotation_occurs_at_shift_safety_wit_2.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_3 : rotation_occurs_at_shift_safety_wit_3.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_4 : rotation_occurs_at_shift_safety_wit_4.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_5 : rotation_occurs_at_shift_safety_wit_5.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_6 : rotation_occurs_at_shift_safety_wit_6.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_7 : rotation_occurs_at_shift_safety_wit_7.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_8 : rotation_occurs_at_shift_safety_wit_8.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_9 : rotation_occurs_at_shift_safety_wit_9.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_10 : rotation_occurs_at_shift_safety_wit_10.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_11 : rotation_occurs_at_shift_safety_wit_11.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_12 : rotation_occurs_at_shift_safety_wit_12.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_13 : rotation_occurs_at_shift_safety_wit_13.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_14 : rotation_occurs_at_shift_safety_wit_14.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_15 : rotation_occurs_at_shift_safety_wit_15.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_16 : rotation_occurs_at_shift_safety_wit_16.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_17 : rotation_occurs_at_shift_safety_wit_17.
Axiom proof_of_rotation_occurs_at_shift_safety_wit_18 : rotation_occurs_at_shift_safety_wit_18.
Axiom proof_of_rotation_occurs_at_shift_entail_wit_1 : rotation_occurs_at_shift_entail_wit_1.
Axiom proof_of_rotation_occurs_at_shift_entail_wit_2_1 : rotation_occurs_at_shift_entail_wit_2_1.
Axiom proof_of_rotation_occurs_at_shift_entail_wit_2_2 : rotation_occurs_at_shift_entail_wit_2_2.
Axiom proof_of_rotation_occurs_at_shift_entail_wit_2_3 : rotation_occurs_at_shift_entail_wit_2_3.
Axiom proof_of_rotation_occurs_at_shift_entail_wit_2_4 : rotation_occurs_at_shift_entail_wit_2_4.
Axiom proof_of_rotation_occurs_at_shift_return_wit_1 : rotation_occurs_at_shift_return_wit_1.
Axiom proof_of_rotation_occurs_at_shift_return_wit_2 : rotation_occurs_at_shift_return_wit_2.
Axiom proof_of_rotation_occurs_at_shift_partial_solve_wit_1_pure : rotation_occurs_at_shift_partial_solve_wit_1_pure.
Axiom proof_of_rotation_occurs_at_shift_partial_solve_wit_1 : rotation_occurs_at_shift_partial_solve_wit_1.
Axiom proof_of_rotation_occurs_at_shift_partial_solve_wit_2_pure : rotation_occurs_at_shift_partial_solve_wit_2_pure.
Axiom proof_of_rotation_occurs_at_shift_partial_solve_wit_2 : rotation_occurs_at_shift_partial_solve_wit_2.
Axiom proof_of_p154_cycpattern_check_safety_wit_1 : p154_cycpattern_check_safety_wit_1.
Axiom proof_of_p154_cycpattern_check_safety_wit_2 : p154_cycpattern_check_safety_wit_2.
Axiom proof_of_p154_cycpattern_check_safety_wit_3 : p154_cycpattern_check_safety_wit_3.
Axiom proof_of_p154_cycpattern_check_safety_wit_4 : p154_cycpattern_check_safety_wit_4.
Axiom proof_of_p154_cycpattern_check_safety_wit_5 : p154_cycpattern_check_safety_wit_5.
Axiom proof_of_p154_cycpattern_check_safety_wit_6 : p154_cycpattern_check_safety_wit_6.
Axiom proof_of_p154_cycpattern_check_safety_wit_7 : p154_cycpattern_check_safety_wit_7.
Axiom proof_of_p154_cycpattern_check_safety_wit_8 : p154_cycpattern_check_safety_wit_8.
Axiom proof_of_p154_cycpattern_check_safety_wit_9 : p154_cycpattern_check_safety_wit_9.
Axiom proof_of_p154_cycpattern_check_safety_wit_10 : p154_cycpattern_check_safety_wit_10.
Axiom proof_of_p154_cycpattern_check_safety_wit_11 : p154_cycpattern_check_safety_wit_11.
Axiom proof_of_p154_cycpattern_check_safety_wit_12 : p154_cycpattern_check_safety_wit_12.
Axiom proof_of_p154_cycpattern_check_safety_wit_13 : p154_cycpattern_check_safety_wit_13.
Axiom proof_of_p154_cycpattern_check_safety_wit_14 : p154_cycpattern_check_safety_wit_14.
Axiom proof_of_p154_cycpattern_check_safety_wit_15 : p154_cycpattern_check_safety_wit_15.
Axiom proof_of_p154_cycpattern_check_safety_wit_16 : p154_cycpattern_check_safety_wit_16.
Axiom proof_of_p154_cycpattern_check_safety_wit_17 : p154_cycpattern_check_safety_wit_17.
Axiom proof_of_p154_cycpattern_check_safety_wit_18 : p154_cycpattern_check_safety_wit_18.
Axiom proof_of_p154_cycpattern_check_safety_wit_19 : p154_cycpattern_check_safety_wit_19.
Axiom proof_of_p154_cycpattern_check_entail_wit_1 : p154_cycpattern_check_entail_wit_1.
Axiom proof_of_p154_cycpattern_check_entail_wit_2_1 : p154_cycpattern_check_entail_wit_2_1.
Axiom proof_of_p154_cycpattern_check_entail_wit_2_2 : p154_cycpattern_check_entail_wit_2_2.
Axiom proof_of_p154_cycpattern_check_entail_wit_2_3 : p154_cycpattern_check_entail_wit_2_3.
Axiom proof_of_p154_cycpattern_check_entail_wit_2_4 : p154_cycpattern_check_entail_wit_2_4.
Axiom proof_of_p154_cycpattern_check_return_wit_1 : p154_cycpattern_check_return_wit_1.
Axiom proof_of_p154_cycpattern_check_return_wit_2 : p154_cycpattern_check_return_wit_2.
Axiom proof_of_p154_cycpattern_check_return_wit_3 : p154_cycpattern_check_return_wit_3.
Axiom proof_of_p154_cycpattern_check_return_wit_4 : p154_cycpattern_check_return_wit_4.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_1_pure : p154_cycpattern_check_partial_solve_wit_1_pure.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_1 : p154_cycpattern_check_partial_solve_wit_1.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_2_pure : p154_cycpattern_check_partial_solve_wit_2_pure.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_2 : p154_cycpattern_check_partial_solve_wit_2.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_3_pure : p154_cycpattern_check_partial_solve_wit_3_pure.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_3 : p154_cycpattern_check_partial_solve_wit_3.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_4_pure : p154_cycpattern_check_partial_solve_wit_4_pure.
Axiom proof_of_p154_cycpattern_check_partial_solve_wit_4 : p154_cycpattern_check_partial_solve_wit_4.

End VC_Correct.
