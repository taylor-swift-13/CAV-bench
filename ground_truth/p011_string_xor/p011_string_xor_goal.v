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
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p011_string_xor -----*)

Definition p011_string_xor_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= retval)) (PreH3 : (retval <= retval_2)) (PreH4 : (retval < retval_2)) (PreH5 : (retval_2 = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "output" ) )) # Ptr  |->_)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p011_string_xor_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= retval)) (PreH3 : (retval <= retval_2)) (PreH4 : (retval < retval_2)) (PreH5 : (retval_2 = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "output" ) )) # Ptr  |->_)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p011_string_xor_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= retval_2)) (PreH3 : (retval <= retval)) (PreH4 : (retval_2 >= retval)) (PreH5 : (retval = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval_2 = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "n1" ) )) # Int  |-> retval_2)
  **  ((( &( "n2" ) )) # Int  |-> retval)
  **  ((( &( "output" ) )) # Ptr  |->_)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p011_string_xor_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= retval)) (PreH3 : (retval_2 <= retval_2)) (PreH4 : (retval >= retval_2)) (PreH5 : (retval_2 = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "output" ) )) # Ptr  |->_)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p011_string_xor_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (l: (@list Z)) (retval_3: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= retval)) (PreH3 : (retval <= retval_2)) (PreH4 : (retval < retval_2)) (PreH5 : (retval_2 = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  (CharArray.full retval_3 (retval + 1 ) l )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "output" ) )) # Ptr  |-> retval_3)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p011_string_xor_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (l: (@list Z)) (retval_3: Z) (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= retval)) (PreH3 : (retval_2 <= retval_2)) (PreH4 : (retval >= retval_2)) (PreH5 : (retval_2 = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  (CharArray.full retval_3 (retval_2 + 1 ) l )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "output" ) )) # Ptr  |-> retval_3)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p011_string_xor_safety_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> na)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p011_string_xor_safety_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p011_string_xor_safety_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> na)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
|--
  “ (49 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 49) ”
.

Definition p011_string_xor_safety_wit_10 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
|--
  “ (49 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 49) ”
.

Definition p011_string_xor_safety_wit_11 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l) ((cons (48) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (na + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> na)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Ptr  |-> output)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p011_string_xor_safety_wit_12 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l) ((cons (48) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (nb + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Ptr  |-> output)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p011_string_xor_safety_wit_13 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l) ((cons (49) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (na + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> na)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Ptr  |-> output)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p011_string_xor_safety_wit_14 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l) ((cons (49) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (nb + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "output" ) )) # Ptr  |-> output)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p011_string_xor_safety_wit_15 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= na)) (PreH2 : ((Zlength (l1)) = na)) (PreH3 : ((Zlength (l2)) = nb)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH6 : (na <= nb)) (PreH7 : (0 <= i)) (PreH8 : (i <= na)) (PreH9 : (na <= na)) (PreH10 : (na <= nb)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> na)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p011_string_xor_safety_wit_16 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= nb)) (PreH2 : ((Zlength (l1)) = na)) (PreH3 : ((Zlength (l2)) = nb)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH6 : (nb < na)) (PreH7 : (0 <= i)) (PreH8 : (i <= nb)) (PreH9 : (nb <= na)) (PreH10 : (nb <= nb)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> nb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p011_string_xor_entail_wit_1_1 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval < retval_2)) (PreH2 : (retval_2 = nb)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH4 : (0 <= (na + 1 ))) (PreH5 : (retval = na)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH7 : (0 <= (nb + 1 ))) (PreH8 : (0 <= na)) (PreH9 : (na < INT_MAX)) (PreH10 : (0 <= nb)) (PreH11 : (nb < INT_MAX)) (PreH12 : ((Zlength (l1)) = na)) (PreH13 : ((Zlength (l2)) = nb)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= retval) ” 
  &&  “ (retval <= retval) ” 
  &&  “ (retval <= retval_2) ” 
  &&  “ (retval < retval_2) ” 
  &&  “ (retval_2 = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (retval = na) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (0 <= na) ” 
  &&  “ (na < INT_MAX) ” 
  &&  “ (0 <= nb) ” 
  &&  “ (nb < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
.

Definition p011_string_xor_entail_wit_1_2 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval >= retval_2)) (PreH2 : (retval_2 = nb)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH4 : (0 <= (na + 1 ))) (PreH5 : (retval = na)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH7 : (0 <= (nb + 1 ))) (PreH8 : (0 <= na)) (PreH9 : (na < INT_MAX)) (PreH10 : (0 <= nb)) (PreH11 : (nb < INT_MAX)) (PreH12 : ((Zlength (l1)) = na)) (PreH13 : ((Zlength (l2)) = nb)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= retval_2) ” 
  &&  “ (retval_2 <= retval) ” 
  &&  “ (retval_2 <= retval_2) ” 
  &&  “ (retval >= retval_2) ” 
  &&  “ (retval_2 = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (retval = na) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (0 <= na) ” 
  &&  “ (na < INT_MAX) ” 
  &&  “ (0 <= nb) ” 
  &&  “ (nb < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0)) ”
  &&  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
.

Definition p011_string_xor_entail_wit_2_1 := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval_3: Z) (l: (@list Z)) (retval: Z) (PreH1 : (0 <= retval_2)) (PreH2 : (retval_2 <= retval_2)) (PreH3 : (retval_2 <= retval_3)) (PreH4 : (retval_2 < retval_3)) (PreH5 : (retval_3 = nb)) (PreH6 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval_2 = na)) (PreH9 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((Znth (k_4) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH18 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) ,
  (CharArray.full retval (retval_2 + 1 ) l )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
  **  ((( &( "n1" ) )) # Int  |-> retval_2)
  **  ((( &( "n2" ) )) # Int  |-> retval_3)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < 0)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> na)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (na + 1 ) )
) \/
(
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval_3: Z) (l: (@list Z)) (retval: Z) (PreH1 : (0 <= (retval_2 + 1 ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= retval_2)) (PreH4 : (retval_2 <= retval_3)) (PreH5 : (retval_2 < retval_3)) (PreH6 : (retval_3 = nb)) (PreH7 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) (PreH8 : (0 <= (na + 1 ))) (PreH9 : (retval_2 = na)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((Znth (k_4) (l1) (0)) <> 0))) (PreH11 : (0 <= (nb + 1 ))) (PreH12 : (0 <= na)) (PreH13 : (na < INT_MAX)) (PreH14 : (0 <= nb)) (PreH15 : (nb < INT_MAX)) (PreH16 : ((Zlength (l1)) = na)) (PreH17 : ((Zlength (l2)) = nb)) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH19 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) ,
  (CharArray.full retval (retval_2 + 1 ) l )
|--
  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < 0)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) ((@nil Z)) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) ((@nil Z)) (0)) = 49)))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (na + 1 ) )
).

Definition p011_string_xor_entail_wit_2_1_split_goal_1 := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval_3: Z) (l: (@list Z)) (retval: Z) (PreH1 : (0 <= (retval_2 + 1 ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= retval_2)) (PreH4 : (retval_2 <= retval_3)) (PreH5 : (retval_2 < retval_3)) (PreH6 : (retval_3 = nb)) (PreH7 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) (PreH8 : (0 <= (na + 1 ))) (PreH9 : (retval_2 = na)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((Znth (k_4) (l1) (0)) <> 0))) (PreH11 : (0 <= (nb + 1 ))) (PreH12 : (0 <= na)) (PreH13 : (na < INT_MAX)) (PreH14 : (0 <= nb)) (PreH15 : (nb < INT_MAX)) (PreH16 : ((Zlength (l1)) = na)) (PreH17 : ((Zlength (l2)) = nb)) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH19 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) ,
  (CharArray.full retval (retval_2 + 1 ) l )
|--
  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < 0)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) ((@nil Z)) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) ((@nil Z)) (0)) = 49)))) ”
.

Definition p011_string_xor_entail_wit_2_1_split_goal_2 := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval_3: Z) (l: (@list Z)) (retval: Z) (PreH1 : (0 <= (retval_2 + 1 ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= retval_2)) (PreH4 : (retval_2 <= retval_3)) (PreH5 : (retval_2 < retval_3)) (PreH6 : (retval_3 = nb)) (PreH7 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) (PreH8 : (0 <= (na + 1 ))) (PreH9 : (retval_2 = na)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((Znth (k_4) (l1) (0)) <> 0))) (PreH11 : (0 <= (nb + 1 ))) (PreH12 : (0 <= na)) (PreH13 : (na < INT_MAX)) (PreH14 : (0 <= nb)) (PreH15 : (nb < INT_MAX)) (PreH16 : ((Zlength (l1)) = na)) (PreH17 : ((Zlength (l2)) = nb)) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH19 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) ,
  (CharArray.full retval (retval_2 + 1 ) l )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition p011_string_xor_entail_wit_2_1_split_goal_3 := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval_3: Z) (l: (@list Z)) (retval: Z) (PreH1 : (0 <= (retval_2 + 1 ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= retval_2)) (PreH4 : (retval_2 <= retval_3)) (PreH5 : (retval_2 < retval_3)) (PreH6 : (retval_3 = nb)) (PreH7 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) (PreH8 : (0 <= (na + 1 ))) (PreH9 : (retval_2 = na)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((Znth (k_4) (l1) (0)) <> 0))) (PreH11 : (0 <= (nb + 1 ))) (PreH12 : (0 <= na)) (PreH13 : (na < INT_MAX)) (PreH14 : (0 <= nb)) (PreH15 : (nb < INT_MAX)) (PreH16 : ((Zlength (l1)) = na)) (PreH17 : ((Zlength (l2)) = nb)) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH19 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) ,
  (CharArray.full retval (retval_2 + 1 ) l )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ”
.

Definition p011_string_xor_entail_wit_2_1_split_goal_4 := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval_3: Z) (l: (@list Z)) (retval: Z) (PreH1 : (0 <= (retval_2 + 1 ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= retval_2)) (PreH4 : (retval_2 <= retval_3)) (PreH5 : (retval_2 < retval_3)) (PreH6 : (retval_3 = nb)) (PreH7 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) (PreH8 : (0 <= (na + 1 ))) (PreH9 : (retval_2 = na)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((Znth (k_4) (l1) (0)) <> 0))) (PreH11 : (0 <= (nb + 1 ))) (PreH12 : (0 <= na)) (PreH13 : (na < INT_MAX)) (PreH14 : (0 <= nb)) (PreH15 : (nb < INT_MAX)) (PreH16 : ((Zlength (l1)) = na)) (PreH17 : ((Zlength (l2)) = nb)) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH19 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) ,
  (CharArray.full retval (retval_2 + 1 ) l )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ”
.

Definition p011_string_xor_entail_wit_2_1_split_goal_spatial := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval_3: Z) (l: (@list Z)) (retval: Z) (PreH1 : (0 <= (retval_2 + 1 ))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= retval_2)) (PreH4 : (retval_2 <= retval_3)) (PreH5 : (retval_2 < retval_3)) (PreH6 : (retval_3 = nb)) (PreH7 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) (PreH8 : (0 <= (na + 1 ))) (PreH9 : (retval_2 = na)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((Znth (k_4) (l1) (0)) <> 0))) (PreH11 : (0 <= (nb + 1 ))) (PreH12 : (0 <= na)) (PreH13 : (na < INT_MAX)) (PreH14 : (0 <= nb)) (PreH15 : (nb < INT_MAX)) (PreH16 : ((Zlength (l1)) = na)) (PreH17 : ((Zlength (l2)) = nb)) (PreH18 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH19 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) ,
  (CharArray.full retval (retval_2 + 1 ) l )
|--
  (CharArray.undef_full retval (na + 1 ) )
.

Definition p011_string_xor_entail_wit_2_2 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval_3: Z) (l: (@list Z)) (retval: Z) (PreH1 : (0 <= retval_3)) (PreH2 : (retval_3 <= retval_2)) (PreH3 : (retval_3 <= retval_3)) (PreH4 : (retval_2 >= retval_3)) (PreH5 : (retval_3 = nb)) (PreH6 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval_2 = na)) (PreH9 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((Znth (k_4) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH18 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) ,
  (CharArray.full retval (retval_3 + 1 ) l )
  **  ((( &( "n" ) )) # Int  |-> retval_3)
  **  ((( &( "n1" ) )) # Int  |-> retval_2)
  **  ((( &( "n2" ) )) # Int  |-> retval_3)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  (EX (out_l: (@list Z)) ,
  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < 0)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> na)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (na + 1 ) ))
  ||
  (EX (out_l: (@list Z)) ,
  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= nb) ” 
  &&  “ (nb <= na) ” 
  &&  “ (nb <= nb) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < 0)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  ((( &( "n1" ) )) # Int  |-> na)
  **  ((( &( "n2" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> nb)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (nb + 1 ) ))
.

Definition p011_string_xor_entail_wit_3_1 := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l_2) ((cons (48) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (na + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> na)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i + 1 ))) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  ((( &( "n" ) )) # Int  |-> na)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output (i + 1 ) out_l )
  **  (CharArray.undef_seg output (i + 1 ) (na + 1 ) )
) \/
(
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons (48) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p011_string_xor_entail_wit_3_1_split_goal_1 := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  ((Zlength ((app (out_l_2) ((cons (48) ((@nil Z))))))) = (i + 1 ))
.

Definition p011_string_xor_entail_wit_3_2 := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l_2) ((cons (48) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (nb + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> nb)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nb) ” 
  &&  “ (nb <= na) ” 
  &&  “ (nb <= nb) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i + 1 ))) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  ((( &( "n" ) )) # Int  |-> nb)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output (i + 1 ) out_l )
  **  (CharArray.undef_seg output (i + 1 ) (nb + 1 ) )
) \/
(
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons (48) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p011_string_xor_entail_wit_3_2_split_goal_1 := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  ((Zlength ((app (out_l_2) ((cons (48) ((@nil Z))))))) = (i + 1 ))
.

Definition p011_string_xor_entail_wit_3_3 := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l_2) ((cons (49) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (na + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> na)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i + 1 ))) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  ((( &( "n" ) )) # Int  |-> na)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output (i + 1 ) out_l )
  **  (CharArray.undef_seg output (i + 1 ) (na + 1 ) )
) \/
(
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons (49) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p011_string_xor_entail_wit_3_3_split_goal_1 := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  ((Zlength ((app (out_l_2) ((cons (49) ((@nil Z))))))) = (i + 1 ))
.

Definition p011_string_xor_entail_wit_3_4 := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l_2) ((cons (49) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (nb + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> nb)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= nb) ” 
  &&  “ (nb <= na) ” 
  &&  “ (nb <= nb) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i + 1 ))) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  ((( &( "n" ) )) # Int  |-> nb)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output (i + 1 ) out_l )
  **  (CharArray.undef_seg output (i + 1 ) (nb + 1 ) )
) \/
(
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons (49) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p011_string_xor_entail_wit_3_4_split_goal_1 := 
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l_2) (0)) = 49))))) ,
  ((Zlength ((app (out_l_2) ((cons (49) ((@nil Z))))))) = (i + 1 ))
.

Definition p011_string_xor_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (nb + 1 ))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (i >= na)) (PreH4 : ((Zlength (l1)) = na)) (PreH5 : ((Zlength (l2)) = nb)) (PreH6 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH7 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) (PreH8 : (na <= nb)) (PreH9 : (0 <= i)) (PreH10 : (i <= na)) (PreH11 : (na <= na)) (PreH12 : (na <= nb)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < i)) -> ((((Znth (k_7) (l1) (0)) = (Znth (k_7) (l2) (0))) /\ ((Znth (k_7) (out_l_2) (0)) = 48)) \/ (((Znth (k_7) (l1) (0)) <> (Znth (k_7) (l2) (0))) /\ ((Znth (k_7) (out_l_2) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (na + 1 ) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (n: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (out_l) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (n = na) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((((Znth (k_4) (l1) (0)) = (Znth (k_4) (l2) (0))) /\ ((Znth (k_4) (out_l) (0)) = 48)) \/ (((Znth (k_4) (l1) (0)) <> (Znth (k_4) (l2) (0))) /\ ((Znth (k_4) (out_l) (0)) = 49)))) ”
  &&  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output (n + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= (nb + 1 ))) (PreH3 : (0 <= (na + 1 ))) (PreH4 : (i >= na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH8 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < i)) -> ((((Znth (k_7) (l1) (0)) = (Znth (k_7) (l2) (0))) /\ ((Znth (k_7) (out_l_2) (0)) = 48)) \/ (((Znth (k_7) (l1) (0)) <> (Znth (k_7) (l2) (0))) /\ ((Znth (k_7) (out_l_2) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < na)) -> ((Znth (k_3) (out_l) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < na)) -> ((((Znth (k_4) (l1) (0)) = (Znth (k_4) (l2) (0))) /\ ((Znth (k_4) (out_l) (0)) = 48)) \/ (((Znth (k_4) (l1) (0)) <> (Znth (k_4) (l2) (0))) /\ ((Znth (k_4) (out_l) (0)) = 49)))) ”
  &&  (CharArray.full output (na + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p011_string_xor_return_wit_2 := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (nb + 1 ))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (i >= nb)) (PreH4 : ((Zlength (l1)) = na)) (PreH5 : ((Zlength (l2)) = nb)) (PreH6 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH7 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) (PreH8 : (nb < na)) (PreH9 : (0 <= i)) (PreH10 : (i <= nb)) (PreH11 : (nb <= na)) (PreH12 : (nb <= nb)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < i)) -> ((((Znth (k_7) (l1) (0)) = (Znth (k_7) (l2) (0))) /\ ((Znth (k_7) (out_l_2) (0)) = 48)) \/ (((Znth (k_7) (l1) (0)) <> (Znth (k_7) (l2) (0))) /\ ((Znth (k_7) (out_l_2) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg output (i + 1 ) (nb + 1 ) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (n: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (out_l) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (n = nb) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < n)) -> ((((Znth (k_4) (l1) (0)) = (Znth (k_4) (l2) (0))) /\ ((Znth (k_4) (out_l) (0)) = 48)) \/ (((Znth (k_4) (l1) (0)) <> (Znth (k_4) (l2) (0))) /\ ((Znth (k_4) (out_l) (0)) = 49)))) ”
  &&  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output (n + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= (nb + 1 ))) (PreH3 : (0 <= (na + 1 ))) (PreH4 : (i >= nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < na)) -> ((Znth (k_5) (l1) (0)) <> 0))) (PreH8 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < nb)) -> ((Znth (k_6) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < i)) -> ((((Znth (k_7) (l1) (0)) = (Znth (k_7) (l2) (0))) /\ ((Znth (k_7) (out_l_2) (0)) = 48)) \/ (((Znth (k_7) (l1) (0)) <> (Znth (k_7) (l2) (0))) /\ ((Znth (k_7) (out_l_2) (0)) = 49))))) ,
  (CharArray.full output (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (out_l) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((((Znth (k_4) (l1) (0)) = (Znth (k_4) (l2) (0))) /\ ((Znth (k_4) (out_l) (0)) = 48)) \/ (((Znth (k_4) (l1) (0)) <> (Znth (k_4) (l2) (0))) /\ ((Znth (k_4) (out_l) (0)) = 49)))) ”
  &&  (CharArray.full output (nb + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p011_string_xor_partial_solve_wit_1_pure := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= na)) (PreH2 : (na < INT_MAX)) (PreH3 : (0 <= nb)) (PreH4 : (nb < INT_MAX)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= na) ” 
  &&  “ (na < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= (nb + 1 ))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= na)) (PreH4 : (na < INT_MAX)) (PreH5 : (0 <= nb)) (PreH6 : (nb < INT_MAX)) (PreH7 : ((Zlength (l1)) = na)) (PreH8 : ((Zlength (l2)) = nb)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ”
).

Definition p011_string_xor_partial_solve_wit_1_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= (nb + 1 ))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= na)) (PreH4 : (na < INT_MAX)) (PreH5 : (0 <= nb)) (PreH6 : (nb < INT_MAX)) (PreH7 : ((Zlength (l1)) = na)) (PreH8 : ((Zlength (l2)) = nb)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n1" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ”
.

Definition p011_string_xor_partial_solve_wit_1_aux := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (PreH1 : (0 <= na)) (PreH2 : (na < INT_MAX)) (PreH3 : (0 <= nb)) (PreH4 : (nb < INT_MAX)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= na) ” 
  &&  “ (na < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (0 <= na) ” 
  &&  “ (na < INT_MAX) ” 
  &&  “ (0 <= nb) ” 
  &&  “ (nb < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0)) ”
  &&  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
.

Definition p011_string_xor_partial_solve_wit_1 := p011_string_xor_partial_solve_wit_1_pure -> p011_string_xor_partial_solve_wit_1_aux.

Definition p011_string_xor_partial_solve_wit_2_pure := 
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (PreH1 : (retval = na)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (0 <= na)) (PreH5 : (na < INT_MAX)) (PreH6 : (0 <= nb)) (PreH7 : (nb < INT_MAX)) (PreH8 : ((Zlength (l1)) = na)) (PreH9 : ((Zlength (l2)) = nb)) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < na)) -> ((Znth (k_3) (l1) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= nb) ” 
  &&  “ (nb < INT_MAX) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0)) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (0 <= (na + 1 ))) (PreH4 : (retval = na)) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH6 : (0 <= (nb + 1 ))) (PreH7 : (0 <= na)) (PreH8 : (na < INT_MAX)) (PreH9 : (0 <= nb)) (PreH10 : (nb < INT_MAX)) (PreH11 : ((Zlength (l1)) = na)) (PreH12 : ((Zlength (l2)) = nb)) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < na)) -> ((Znth (k_3) (l1) (0)) <> 0))) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0)) ”
).

Definition p011_string_xor_partial_solve_wit_2_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (0 <= (na + 1 ))) (PreH4 : (retval = na)) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH6 : (0 <= (nb + 1 ))) (PreH7 : (0 <= na)) (PreH8 : (na < INT_MAX)) (PreH9 : (0 <= nb)) (PreH10 : (nb < INT_MAX)) (PreH11 : ((Zlength (l1)) = na)) (PreH12 : ((Zlength (l2)) = nb)) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < na)) -> ((Znth (k_3) (l1) (0)) <> 0))) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) ,
  ((( &( "n2" ) )) # Int  |->_)
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0)) ”
.

Definition p011_string_xor_partial_solve_wit_2_aux := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (PreH1 : (retval = na)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (0 <= na)) (PreH5 : (na < INT_MAX)) (PreH6 : (0 <= nb)) (PreH7 : (nb < INT_MAX)) (PreH8 : ((Zlength (l1)) = na)) (PreH9 : ((Zlength (l2)) = nb)) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < na)) -> ((Znth (k_3) (l1) (0)) <> 0))) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0))) ,
  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= nb) ” 
  &&  “ (nb < INT_MAX) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (retval = na) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (0 <= na) ” 
  &&  “ (na < INT_MAX) ” 
  &&  “ (0 <= nb) ” 
  &&  “ (nb < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < na)) -> ((Znth (k_3) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < nb)) -> ((Znth (k_4) (l2) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
.

Definition p011_string_xor_partial_solve_wit_2 := p011_string_xor_partial_solve_wit_2_pure -> p011_string_xor_partial_solve_wit_2_aux.

Definition p011_string_xor_partial_solve_wit_3_pure := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= retval)) (PreH3 : (retval <= retval_2)) (PreH4 : (retval < retval_2)) (PreH5 : (retval_2 = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "n1" ) )) # Int  |-> retval)
  **  ((( &( "n2" ) )) # Int  |-> retval_2)
  **  ((( &( "output" ) )) # Ptr  |->_)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p011_string_xor_partial_solve_wit_3_aux := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= retval)) (PreH3 : (retval <= retval_2)) (PreH4 : (retval < retval_2)) (PreH5 : (retval_2 = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= retval) ” 
  &&  “ (retval <= retval_2) ” 
  &&  “ (retval < retval_2) ” 
  &&  “ (retval_2 = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (retval = na) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (0 <= na) ” 
  &&  “ (na < INT_MAX) ” 
  &&  “ (0 <= nb) ” 
  &&  “ (nb < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
.

Definition p011_string_xor_partial_solve_wit_3 := p011_string_xor_partial_solve_wit_3_pure -> p011_string_xor_partial_solve_wit_3_aux.

Definition p011_string_xor_partial_solve_wit_4_pure := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= retval_2)) (PreH3 : (retval <= retval)) (PreH4 : (retval_2 >= retval)) (PreH5 : (retval = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval_2 = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "n1" ) )) # Int  |-> retval_2)
  **  ((( &( "n2" ) )) # Int  |-> retval)
  **  ((( &( "output" ) )) # Ptr  |->_)
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((( &( "b" ) )) # Ptr  |-> b_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p011_string_xor_partial_solve_wit_4_aux := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (0 <= retval)) (PreH2 : (retval <= retval_2)) (PreH3 : (retval <= retval)) (PreH4 : (retval_2 >= retval)) (PreH5 : (retval = nb)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0))) (PreH7 : (0 <= (na + 1 ))) (PreH8 : (retval_2 = na)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH10 : (0 <= (nb + 1 ))) (PreH11 : (0 <= na)) (PreH12 : (na < INT_MAX)) (PreH13 : (0 <= nb)) (PreH14 : (nb < INT_MAX)) (PreH15 : ((Zlength (l1)) = na)) (PreH16 : ((Zlength (l2)) = nb)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0))) (PreH18 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= retval_2) ” 
  &&  “ (retval <= retval) ” 
  &&  “ (retval_2 >= retval) ” 
  &&  “ (retval = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < nb)) -> ((Znth (k) (l2) (0)) <> 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (retval_2 = na) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (0 <= na) ” 
  &&  “ (na < INT_MAX) ” 
  &&  “ (0 <= nb) ” 
  &&  “ (nb < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < na)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < nb)) -> ((Znth (k_3) (l2) (0)) <> 0)) ”
  &&  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
.

Definition p011_string_xor_partial_solve_wit_4 := p011_string_xor_partial_solve_wit_4_pure -> p011_string_xor_partial_solve_wit_4_aux.

Definition p011_string_xor_partial_solve_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < na)) (PreH2 : ((Zlength (l1)) = na)) (PreH3 : ((Zlength (l2)) = nb)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH6 : (na <= nb)) (PreH7 : (0 <= i)) (PreH8 : (i <= na)) (PreH9 : (na <= na)) (PreH10 : (na <= nb)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
|--
  “ (0 <= (nb + 1 )) ” 
  &&  “ (i < na) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((a_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i a_pre i 0 (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
.

Definition p011_string_xor_partial_solve_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < nb)) (PreH2 : ((Zlength (l1)) = na)) (PreH3 : ((Zlength (l2)) = nb)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH6 : (nb < na)) (PreH7 : (0 <= i)) (PreH8 : (i <= nb)) (PreH9 : (nb <= na)) (PreH10 : (nb <= nb)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
|--
  “ (0 <= (nb + 1 )) ” 
  &&  “ (i < nb) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nb) ” 
  &&  “ (nb <= na) ” 
  &&  “ (nb <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((a_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i a_pre i 0 (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
.

Definition p011_string_xor_partial_solve_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (nb + 1 ))) (PreH2 : (i < na)) (PreH3 : ((Zlength (l1)) = na)) (PreH4 : ((Zlength (l2)) = nb)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH7 : (na <= nb)) (PreH8 : (0 <= i)) (PreH9 : (i <= na)) (PreH10 : (na <= na)) (PreH11 : (na <= nb)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
|--
  “ (0 <= (na + 1 )) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (i < na) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((b_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i b_pre i 0 (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
.

Definition p011_string_xor_partial_solve_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (nb + 1 ))) (PreH2 : (i < nb)) (PreH3 : ((Zlength (l1)) = na)) (PreH4 : ((Zlength (l2)) = nb)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH7 : (nb < na)) (PreH8 : (0 <= i)) (PreH9 : (i <= nb)) (PreH10 : (nb <= na)) (PreH11 : (nb <= nb)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
|--
  “ (0 <= (na + 1 )) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (i < nb) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nb) ” 
  &&  “ (nb <= na) ” 
  &&  “ (nb <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((b_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i b_pre i 0 (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
.

Definition p011_string_xor_partial_solve_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
|--
  “ ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (i < na) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((output + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i output i i (na + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
.

Definition p011_string_xor_partial_solve_wit_10 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
|--
  “ ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) = (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (i < nb) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nb) ” 
  &&  “ (nb <= na) ” 
  &&  “ (nb <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((output + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i output i i (nb + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
.

Definition p011_string_xor_partial_solve_wit_11 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < na)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (na <= nb)) (PreH10 : (0 <= i)) (PreH11 : (i <= na)) (PreH12 : (na <= na)) (PreH13 : (na <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
|--
  “ ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (i < na) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((output + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i output i i (na + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
.

Definition p011_string_xor_partial_solve_wit_12 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0))) (PreH2 : (0 <= (na + 1 ))) (PreH3 : (0 <= (nb + 1 ))) (PreH4 : (i < nb)) (PreH5 : ((Zlength (l1)) = na)) (PreH6 : ((Zlength (l2)) = nb)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH9 : (nb < na)) (PreH10 : (0 <= i)) (PreH11 : (i <= nb)) (PreH12 : (nb <= na)) (PreH13 : (nb <= nb)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
|--
  “ ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <> (Znth i (app (l2) ((cons (0) ((@nil Z))))) 0)) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (0 <= (nb + 1 )) ” 
  &&  “ (i < nb) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nb) ” 
  &&  “ (nb <= na) ” 
  &&  “ (nb <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((output + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i output i i (nb + 1 ) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
.

Definition p011_string_xor_partial_solve_wit_13 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= na)) (PreH2 : ((Zlength (l1)) = na)) (PreH3 : ((Zlength (l2)) = nb)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH6 : (na <= nb)) (PreH7 : (0 <= i)) (PreH8 : (i <= na)) (PreH9 : (na <= na)) (PreH10 : (na <= nb)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (na + 1 ) )
|--
  “ (0 <= (nb + 1 )) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (i >= na) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (na <= nb) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= na) ” 
  &&  “ (na <= na) ” 
  &&  “ (na <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((output + (na * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i output na i (na + 1 ) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
.

Definition p011_string_xor_partial_solve_wit_14 := 
forall (b_pre: Z) (a_pre: Z) (nb: Z) (na: Z) (l2: (@list Z)) (l1: (@list Z)) (output: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= nb)) (PreH2 : ((Zlength (l1)) = na)) (PreH3 : ((Zlength (l2)) = nb)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0))) (PreH6 : (nb < na)) (PreH7 : (0 <= i)) (PreH8 : (i <= nb)) (PreH9 : (nb <= na)) (PreH10 : (nb <= nb)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49))))) ,
  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
  **  (CharArray.undef_seg output i (nb + 1 ) )
|--
  “ (0 <= (nb + 1 )) ” 
  &&  “ (0 <= (na + 1 )) ” 
  &&  “ (i >= nb) ” 
  &&  “ ((Zlength (l1)) = na) ” 
  &&  “ ((Zlength (l2)) = nb) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < na)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < nb)) -> ((Znth (k_2) (l2) (0)) <> 0)) ” 
  &&  “ (nb < na) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= nb) ” 
  &&  “ (nb <= na) ” 
  &&  “ (nb <= nb) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (l1) (0)) = (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 48)) \/ (((Znth (k_3) (l1) (0)) <> (Znth (k_3) (l2) (0))) /\ ((Znth (k_3) (out_l) (0)) = 49)))) ”
  &&  (((output + (nb * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i output nb i (nb + 1 ) )
  **  (CharArray.full a_pre (na + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full b_pre (nb + 1 ) (app (l2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full output i out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p011_string_xor_safety_wit_1 : p011_string_xor_safety_wit_1.
Axiom proof_of_p011_string_xor_safety_wit_2 : p011_string_xor_safety_wit_2.
Axiom proof_of_p011_string_xor_safety_wit_3 : p011_string_xor_safety_wit_3.
Axiom proof_of_p011_string_xor_safety_wit_4 : p011_string_xor_safety_wit_4.
Axiom proof_of_p011_string_xor_safety_wit_5 : p011_string_xor_safety_wit_5.
Axiom proof_of_p011_string_xor_safety_wit_6 : p011_string_xor_safety_wit_6.
Axiom proof_of_p011_string_xor_safety_wit_7 : p011_string_xor_safety_wit_7.
Axiom proof_of_p011_string_xor_safety_wit_8 : p011_string_xor_safety_wit_8.
Axiom proof_of_p011_string_xor_safety_wit_9 : p011_string_xor_safety_wit_9.
Axiom proof_of_p011_string_xor_safety_wit_10 : p011_string_xor_safety_wit_10.
Axiom proof_of_p011_string_xor_safety_wit_11 : p011_string_xor_safety_wit_11.
Axiom proof_of_p011_string_xor_safety_wit_12 : p011_string_xor_safety_wit_12.
Axiom proof_of_p011_string_xor_safety_wit_13 : p011_string_xor_safety_wit_13.
Axiom proof_of_p011_string_xor_safety_wit_14 : p011_string_xor_safety_wit_14.
Axiom proof_of_p011_string_xor_safety_wit_15 : p011_string_xor_safety_wit_15.
Axiom proof_of_p011_string_xor_safety_wit_16 : p011_string_xor_safety_wit_16.
Axiom proof_of_p011_string_xor_entail_wit_1_1 : p011_string_xor_entail_wit_1_1.
Axiom proof_of_p011_string_xor_entail_wit_1_2 : p011_string_xor_entail_wit_1_2.
Axiom proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Axiom proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Axiom proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Axiom proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Axiom proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Axiom proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Axiom proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Axiom proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Axiom proof_of_p011_string_xor_partial_solve_wit_1_pure : p011_string_xor_partial_solve_wit_1_pure.
Axiom proof_of_p011_string_xor_partial_solve_wit_1 : p011_string_xor_partial_solve_wit_1.
Axiom proof_of_p011_string_xor_partial_solve_wit_2_pure : p011_string_xor_partial_solve_wit_2_pure.
Axiom proof_of_p011_string_xor_partial_solve_wit_2 : p011_string_xor_partial_solve_wit_2.
Axiom proof_of_p011_string_xor_partial_solve_wit_3_pure : p011_string_xor_partial_solve_wit_3_pure.
Axiom proof_of_p011_string_xor_partial_solve_wit_3 : p011_string_xor_partial_solve_wit_3.
Axiom proof_of_p011_string_xor_partial_solve_wit_4_pure : p011_string_xor_partial_solve_wit_4_pure.
Axiom proof_of_p011_string_xor_partial_solve_wit_4 : p011_string_xor_partial_solve_wit_4.
Axiom proof_of_p011_string_xor_partial_solve_wit_5 : p011_string_xor_partial_solve_wit_5.
Axiom proof_of_p011_string_xor_partial_solve_wit_6 : p011_string_xor_partial_solve_wit_6.
Axiom proof_of_p011_string_xor_partial_solve_wit_7 : p011_string_xor_partial_solve_wit_7.
Axiom proof_of_p011_string_xor_partial_solve_wit_8 : p011_string_xor_partial_solve_wit_8.
Axiom proof_of_p011_string_xor_partial_solve_wit_9 : p011_string_xor_partial_solve_wit_9.
Axiom proof_of_p011_string_xor_partial_solve_wit_10 : p011_string_xor_partial_solve_wit_10.
Axiom proof_of_p011_string_xor_partial_solve_wit_11 : p011_string_xor_partial_solve_wit_11.
Axiom proof_of_p011_string_xor_partial_solve_wit_12 : p011_string_xor_partial_solve_wit_12.
Axiom proof_of_p011_string_xor_partial_solve_wit_13 : p011_string_xor_partial_solve_wit_13.
Axiom proof_of_p011_string_xor_partial_solve_wit_14 : p011_string_xor_partial_solve_wit_14.

End VC_Correct.
