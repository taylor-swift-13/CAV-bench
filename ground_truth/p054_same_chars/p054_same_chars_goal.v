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
Require Import p054_same_chars.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p054_same_chars -----*)

Definition p054_same_chars_safety_wit_1 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = n1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (0 <= (n0 + 1 ))) (PreH4 : (retval = n0)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "len1" ) )) # Int  |-> retval_2)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p054_same_chars_safety_wit_2 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH2 : (retval <> 0)) (PreH3 : (char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 )) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (i < n0)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n0)) (PreH20 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p054_same_chars_safety_wit_3 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : ~((char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 ))) (PreH3 : (0 <= (n0 + 1 ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (i < n0)) (PreH6 : (0 <= n0)) (PreH7 : (n0 < INT_MAX)) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : ((Zlength (l0)) = n0)) (PreH11 : ((Zlength (l1)) = n1)) (PreH12 : (problem_54_pre l0 l1 )) (PreH13 : (ascii_range l0 )) (PreH14 : (ascii_range l1 )) (PreH15 : (no_zero l0 )) (PreH16 : (no_zero l1 )) (PreH17 : (0 <= i)) (PreH18 : (i <= n0)) (PreH19 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p054_same_chars_safety_wit_4 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 )) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (i < n0)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n0)) (PreH21 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p054_same_chars_safety_wit_5 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 ))) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (i < n0)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n0)) (PreH20 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p054_same_chars_safety_wit_6 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 ))) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (i < n0)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n0)) (PreH20 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p054_same_chars_safety_wit_7 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 )) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (i < n0)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n0)) (PreH21 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p054_same_chars_safety_wit_8 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (0 <= i)) (PreH14 : (i <= n0)) (PreH15 : (same_chars_prefix i l0 l1 )) ,
  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p054_same_chars_safety_wit_9 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH2 : (retval <> 0)) (PreH3 : (char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 )) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (i < n1)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (same_chars_all l0 l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n1)) (PreH21 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p054_same_chars_safety_wit_10 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : ~((char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 ))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (i < n1)) (PreH6 : (0 <= n0)) (PreH7 : (n0 < INT_MAX)) (PreH8 : (0 <= n1)) (PreH9 : (n1 < INT_MAX)) (PreH10 : ((Zlength (l0)) = n0)) (PreH11 : ((Zlength (l1)) = n1)) (PreH12 : (problem_54_pre l0 l1 )) (PreH13 : (ascii_range l0 )) (PreH14 : (ascii_range l1 )) (PreH15 : (no_zero l0 )) (PreH16 : (no_zero l1 )) (PreH17 : (same_chars_all l0 l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n1)) (PreH20 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p054_same_chars_safety_wit_11 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 )) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (0 <= (n0 + 1 ))) (PreH7 : (i < n1)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (same_chars_all l0 l1 )) (PreH20 : (0 <= i)) (PreH21 : (i <= n1)) (PreH22 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p054_same_chars_safety_wit_12 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (i < n1)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (same_chars_all l0 l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n1)) (PreH21 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p054_same_chars_safety_wit_13 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (i < n1)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (same_chars_all l0 l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n1)) (PreH21 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "found" ) )) # Ptr  |-> retval)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p054_same_chars_safety_wit_14 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 )) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (0 <= (n0 + 1 ))) (PreH7 : (i < n1)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (same_chars_all l0 l1 )) (PreH20 : (0 <= i)) (PreH21 : (i <= n1)) (PreH22 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p054_same_chars_safety_wit_15 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n1)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (same_chars_all l0 l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n1)) (PreH16 : (same_chars_prefix i l1 l0 )) ,
  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p054_same_chars_entail_wit_1 := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = n1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (0 <= (n0 + 1 ))) (PreH4 : (retval = n0)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "len1" ) )) # Int  |-> retval_2)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "len0" ) )) # Int  |-> retval)
|--
  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (same_chars_prefix 0 l0 l1 ) ”
  &&  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = n1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (0 <= (n0 + 1 ))) (PreH4 : (retval = n0)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) ,
  TT && emp 
|--
  “ (same_chars_prefix 0 l0 l1 ) ”
  &&  emp
).

Definition p054_same_chars_entail_wit_1_split_goal_1 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = n1)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (0 <= (n0 + 1 ))) (PreH4 : (retval = n0)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) ,
  (same_chars_prefix 0 l0 l1 )
.

Definition p054_same_chars_entail_wit_2 := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 )) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (i < n0)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n0)) (PreH21 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n0) ” 
  &&  “ (same_chars_prefix (i + 1 ) l0 l1 ) ”
  &&  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 )) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (i < n0)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n0)) (PreH21 : (same_chars_prefix i l0 l1 )) ,
  TT && emp 
|--
  “ (same_chars_prefix (i + 1 ) l0 l1 ) ”
  &&  emp
).

Definition p054_same_chars_entail_wit_2_split_goal_1 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 )) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (i < n0)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n0)) (PreH21 : (same_chars_prefix i l0 l1 )) ,
  (same_chars_prefix (i + 1 ) l0 l1 )
.

Definition p054_same_chars_entail_wit_3 := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (0 <= i)) (PreH14 : (i <= n0)) (PreH15 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ” 
  &&  “ (same_chars_all l0 l1 ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (same_chars_prefix 0 l1 l0 ) ”
  &&  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (0 <= i)) (PreH14 : (i <= n0)) (PreH15 : (same_chars_prefix i l0 l1 )) ,
  TT && emp 
|--
  “ (same_chars_prefix 0 l1 l0 ) ” 
  &&  “ (same_chars_all l0 l1 ) ”
  &&  emp
).

Definition p054_same_chars_entail_wit_3_split_goal_1 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (0 <= i)) (PreH14 : (i <= n0)) (PreH15 : (same_chars_prefix i l0 l1 )) ,
  (same_chars_prefix 0 l1 l0 )
.

Definition p054_same_chars_entail_wit_3_split_goal_2 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (0 <= i)) (PreH14 : (i <= n0)) (PreH15 : (same_chars_prefix i l0 l1 )) ,
  (same_chars_all l0 l1 )
.

Definition p054_same_chars_entail_wit_4 := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 )) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (0 <= (n0 + 1 ))) (PreH7 : (i < n1)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (same_chars_all l0 l1 )) (PreH20 : (0 <= i)) (PreH21 : (i <= n1)) (PreH22 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ” 
  &&  “ (same_chars_all l0 l1 ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n1) ” 
  &&  “ (same_chars_prefix (i + 1 ) l1 l0 ) ”
  &&  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 )) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (0 <= (n0 + 1 ))) (PreH7 : (i < n1)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (same_chars_all l0 l1 )) (PreH20 : (0 <= i)) (PreH21 : (i <= n1)) (PreH22 : (same_chars_prefix i l1 l0 )) ,
  TT && emp 
|--
  “ (same_chars_prefix (i + 1 ) l1 l0 ) ”
  &&  emp
).

Definition p054_same_chars_entail_wit_4_split_goal_1 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))) (PreH3 : (retval <> 0)) (PreH4 : (char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 )) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (0 <= (n0 + 1 ))) (PreH7 : (i < n1)) (PreH8 : (0 <= n0)) (PreH9 : (n0 < INT_MAX)) (PreH10 : (0 <= n1)) (PreH11 : (n1 < INT_MAX)) (PreH12 : ((Zlength (l0)) = n0)) (PreH13 : ((Zlength (l1)) = n1)) (PreH14 : (problem_54_pre l0 l1 )) (PreH15 : (ascii_range l0 )) (PreH16 : (ascii_range l1 )) (PreH17 : (no_zero l0 )) (PreH18 : (no_zero l1 )) (PreH19 : (same_chars_all l0 l1 )) (PreH20 : (0 <= i)) (PreH21 : (i <= n1)) (PreH22 : (same_chars_prefix i l1 l0 )) ,
  (same_chars_prefix (i + 1 ) l1 l0 )
.

Definition p054_same_chars_return_wit_1 := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n1)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (same_chars_all l0 l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n1)) (PreH16 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ (problem_54_spec l0 l1 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0)) ”
  &&  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n1)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (same_chars_all l0 l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n1)) (PreH16 : (same_chars_prefix i l1 l0 )) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ” 
  &&  “ (problem_54_spec l0 l1 1 ) ”
  &&  emp
).

Definition p054_same_chars_return_wit_1_split_goal_1 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n1)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (same_chars_all l0 l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n1)) (PreH16 : (same_chars_prefix i l1 l0 )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0))
.

Definition p054_same_chars_return_wit_1_split_goal_2 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n1)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (same_chars_all l0 l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n1)) (PreH16 : (same_chars_prefix i l1 l0 )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))
.

Definition p054_same_chars_return_wit_1_split_goal_3 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i >= n1)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (same_chars_all l0 l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n1)) (PreH16 : (same_chars_prefix i l1 l0 )) ,
  (problem_54_spec l0 l1 1 )
.

Definition p054_same_chars_return_wit_2 := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (i < n1)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (same_chars_all l0 l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n1)) (PreH21 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ (problem_54_spec l0 l1 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0)) ”
  &&  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (i < n1)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (same_chars_all l0 l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n1)) (PreH21 : (same_chars_prefix i l1 l0 )) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ” 
  &&  “ (problem_54_spec l0 l1 0 ) ”
  &&  emp
).

Definition p054_same_chars_return_wit_2_split_goal_1 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (i < n1)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (same_chars_all l0 l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n1)) (PreH21 : (same_chars_prefix i l1 l0 )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0))
.

Definition p054_same_chars_return_wit_2_split_goal_2 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (i < n1)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (same_chars_all l0 l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n1)) (PreH21 : (same_chars_prefix i l1 l0 )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))
.

Definition p054_same_chars_return_wit_2_split_goal_3 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) l0 ))) (PreH4 : (0 <= (n1 + 1 ))) (PreH5 : (0 <= (n0 + 1 ))) (PreH6 : (i < n1)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (same_chars_all l0 l1 )) (PreH19 : (0 <= i)) (PreH20 : (i <= n1)) (PreH21 : (same_chars_prefix i l1 l0 )) ,
  (problem_54_spec l0 l1 0 )
.

Definition p054_same_chars_return_wit_3 := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 ))) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (i < n0)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n0)) (PreH20 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ (problem_54_spec l0 l1 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0)) ”
  &&  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
) \/
(
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 ))) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (i < n0)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n0)) (PreH20 : (same_chars_prefix i l0 l1 )) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ” 
  &&  “ (problem_54_spec l0 l1 0 ) ”
  &&  emp
).

Definition p054_same_chars_return_wit_3_split_goal_1 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 ))) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (i < n0)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n0)) (PreH20 : (same_chars_prefix i l0 l1 )) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n1)) -> ((Znth (k_2) (l1) (0)) <> 0))
.

Definition p054_same_chars_return_wit_3_split_goal_2 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 ))) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (i < n0)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n0)) (PreH20 : (same_chars_prefix i l0 l1 )) ,
  forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0))
.

Definition p054_same_chars_return_wit_3_split_goal_3 := 
forall (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = 0)) (PreH3 : ~((char_in (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) l1 ))) (PreH4 : (0 <= (n0 + 1 ))) (PreH5 : (0 <= (n1 + 1 ))) (PreH6 : (i < n0)) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) (PreH18 : (0 <= i)) (PreH19 : (i <= n0)) (PreH20 : (same_chars_prefix i l0 l1 )) ,
  (problem_54_spec l0 l1 0 )
.

Definition p054_same_chars_partial_solve_wit_1_pure := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= n1)) (PreH4 : (n1 < INT_MAX)) (PreH5 : ((Zlength (l0)) = n0)) (PreH6 : ((Zlength (l1)) = n1)) (PreH7 : (problem_54_pre l0 l1 )) (PreH8 : (ascii_range l0 )) (PreH9 : (ascii_range l1 )) (PreH10 : (no_zero l0 )) (PreH11 : (no_zero l1 )) ,
  ((( &( "len0" ) )) # Int  |->_)
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ”
) \/
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= (n0 + 1 ))) (PreH3 : (0 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (0 <= n1)) (PreH6 : (n1 < INT_MAX)) (PreH7 : ((Zlength (l0)) = n0)) (PreH8 : ((Zlength (l1)) = n1)) (PreH9 : (problem_54_pre l0 l1 )) (PreH10 : (ascii_range l0 )) (PreH11 : (ascii_range l1 )) (PreH12 : (no_zero l0 )) (PreH13 : (no_zero l1 )) ,
  ((( &( "len0" ) )) # Int  |->_)
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ”
).

Definition p054_same_chars_partial_solve_wit_1_pure_split_goal_1 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (0 <= (n0 + 1 ))) (PreH3 : (0 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (0 <= n1)) (PreH6 : (n1 < INT_MAX)) (PreH7 : ((Zlength (l0)) = n0)) (PreH8 : ((Zlength (l1)) = n1)) (PreH9 : (problem_54_pre l0 l1 )) (PreH10 : (ascii_range l0 )) (PreH11 : (ascii_range l1 )) (PreH12 : (no_zero l0 )) (PreH13 : (no_zero l1 )) ,
  ((( &( "len0" ) )) # Int  |->_)
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ”
.

Definition p054_same_chars_partial_solve_wit_1_aux := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (PreH1 : (0 <= n0)) (PreH2 : (n0 < INT_MAX)) (PreH3 : (0 <= n1)) (PreH4 : (n1 < INT_MAX)) (PreH5 : ((Zlength (l0)) = n0)) (PreH6 : ((Zlength (l1)) = n1)) (PreH7 : (problem_54_pre l0 l1 )) (PreH8 : (ascii_range l0 )) (PreH9 : (ascii_range l1 )) (PreH10 : (no_zero l0 )) (PreH11 : (no_zero l1 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ”
  &&  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
.

Definition p054_same_chars_partial_solve_wit_1 := p054_same_chars_partial_solve_wit_1_pure -> p054_same_chars_partial_solve_wit_1_aux.

Definition p054_same_chars_partial_solve_wit_2_pure := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (retval: Z) (PreH1 : (retval = n0)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n0)) -> ((Znth (k_2) (l0) (0)) <> 0))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (0 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= n1)) (PreH7 : (n1 < INT_MAX)) (PreH8 : ((Zlength (l0)) = n0)) (PreH9 : ((Zlength (l1)) = n1)) (PreH10 : (problem_54_pre l0 l1 )) (PreH11 : (ascii_range l0 )) (PreH12 : (ascii_range l1 )) (PreH13 : (no_zero l0 )) (PreH14 : (no_zero l1 )) ,
  ((( &( "len1" ) )) # Int  |->_)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0)) ”
) \/
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (0 <= (n0 + 1 ))) (PreH4 : (retval = n0)) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n0)) -> ((Znth (k_2) (l0) (0)) <> 0))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) ,
  ((( &( "len1" ) )) # Int  |->_)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0)) ”
).

Definition p054_same_chars_partial_solve_wit_2_pure_split_goal_1 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (retval: Z) (PreH1 : (retval <= INT_MAX)) (PreH2 : (retval >= INT_MIN)) (PreH3 : (0 <= (n0 + 1 ))) (PreH4 : (retval = n0)) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n0)) -> ((Znth (k_2) (l0) (0)) <> 0))) (PreH6 : (0 <= (n1 + 1 ))) (PreH7 : (0 <= n0)) (PreH8 : (n0 < INT_MAX)) (PreH9 : (0 <= n1)) (PreH10 : (n1 < INT_MAX)) (PreH11 : ((Zlength (l0)) = n0)) (PreH12 : ((Zlength (l1)) = n1)) (PreH13 : (problem_54_pre l0 l1 )) (PreH14 : (ascii_range l0 )) (PreH15 : (ascii_range l1 )) (PreH16 : (no_zero l0 )) (PreH17 : (no_zero l1 )) ,
  ((( &( "len1" ) )) # Int  |->_)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0)) ”
.

Definition p054_same_chars_partial_solve_wit_2_aux := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (retval: Z) (PreH1 : (retval = n0)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n0)) -> ((Znth (k_2) (l0) (0)) <> 0))) (PreH3 : (0 <= (n1 + 1 ))) (PreH4 : (0 <= n0)) (PreH5 : (n0 < INT_MAX)) (PreH6 : (0 <= n1)) (PreH7 : (n1 < INT_MAX)) (PreH8 : ((Zlength (l0)) = n0)) (PreH9 : ((Zlength (l1)) = n1)) (PreH10 : (problem_54_pre l0 l1 )) (PreH11 : (ascii_range l0 )) (PreH12 : (ascii_range l1 )) (PreH13 : (no_zero l0 )) (PreH14 : (no_zero l1 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (retval = n0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n0)) -> ((Znth (k_2) (l0) (0)) <> 0)) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ”
  &&  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
.

Definition p054_same_chars_partial_solve_wit_2 := p054_same_chars_partial_solve_wit_2_pure -> p054_same_chars_partial_solve_wit_2_aux.

Definition p054_same_chars_partial_solve_wit_3 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i < n0)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (0 <= i)) (PreH14 : (i <= n0)) (PreH15 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n1 + 1 )) ” 
  &&  “ (i < n0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (same_chars_prefix i l0 l1 ) ”
  &&  (((s0_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s0_pre i 0 (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
.

Definition p054_same_chars_partial_solve_wit_4_pure := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (i < n0)) (PreH3 : (0 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (0 <= n1)) (PreH6 : (n1 < INT_MAX)) (PreH7 : ((Zlength (l0)) = n0)) (PreH8 : ((Zlength (l1)) = n1)) (PreH9 : (problem_54_pre l0 l1 )) (PreH10 : (ascii_range l0 )) (PreH11 : (ascii_range l1 )) (PreH12 : (no_zero l0 )) (PreH13 : (no_zero l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n0)) (PreH16 : (same_chars_prefix i l0 l1 )) ,
  ((( &( "found" ) )) # Ptr  |->_)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0)) ”
) \/
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (n0 <= INT_MAX)) (PreH4 : ((Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n1 >= INT_MIN)) (PreH7 : (n0 >= INT_MIN)) (PreH8 : ((Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) >= INT_MIN)) (PreH9 : (0 <= (n0 + 1 ))) (PreH10 : (0 <= (n1 + 1 ))) (PreH11 : (i < n0)) (PreH12 : (0 <= n0)) (PreH13 : (n0 < INT_MAX)) (PreH14 : (0 <= n1)) (PreH15 : (n1 < INT_MAX)) (PreH16 : ((Zlength (l0)) = n0)) (PreH17 : ((Zlength (l1)) = n1)) (PreH18 : (problem_54_pre l0 l1 )) (PreH19 : (ascii_range l0 )) (PreH20 : (ascii_range l1 )) (PreH21 : (no_zero l0 )) (PreH22 : (no_zero l1 )) (PreH23 : (0 <= i)) (PreH24 : (i <= n0)) (PreH25 : (same_chars_prefix i l0 l1 )) ,
  ((( &( "found" ) )) # Ptr  |->_)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0)) ”
).

Definition p054_same_chars_partial_solve_wit_4_pure_split_goal_1 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (n0 <= INT_MAX)) (PreH4 : ((Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n1 >= INT_MIN)) (PreH7 : (n0 >= INT_MIN)) (PreH8 : ((Znth i (app (l0) ((cons (0) ((@nil Z))))) 0) >= INT_MIN)) (PreH9 : (0 <= (n0 + 1 ))) (PreH10 : (0 <= (n1 + 1 ))) (PreH11 : (i < n0)) (PreH12 : (0 <= n0)) (PreH13 : (n0 < INT_MAX)) (PreH14 : (0 <= n1)) (PreH15 : (n1 < INT_MAX)) (PreH16 : ((Zlength (l0)) = n0)) (PreH17 : ((Zlength (l1)) = n1)) (PreH18 : (problem_54_pre l0 l1 )) (PreH19 : (ascii_range l0 )) (PreH20 : (ascii_range l1 )) (PreH21 : (no_zero l0 )) (PreH22 : (no_zero l1 )) (PreH23 : (0 <= i)) (PreH24 : (i <= n0)) (PreH25 : (same_chars_prefix i l0 l1 )) ,
  ((( &( "found" ) )) # Ptr  |->_)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l0) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0)) ”
.

Definition p054_same_chars_partial_solve_wit_4_aux := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (0 <= (n1 + 1 ))) (PreH2 : (i < n0)) (PreH3 : (0 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (0 <= n1)) (PreH6 : (n1 < INT_MAX)) (PreH7 : ((Zlength (l0)) = n0)) (PreH8 : ((Zlength (l1)) = n1)) (PreH9 : (problem_54_pre l0 l1 )) (PreH10 : (ascii_range l0 )) (PreH11 : (ascii_range l1 )) (PreH12 : (no_zero l0 )) (PreH13 : (no_zero l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n0)) (PreH16 : (same_chars_prefix i l0 l1 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n1)) -> ((Znth (k) (l1) (0)) <> 0)) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (i < n0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n0) ” 
  &&  “ (same_chars_prefix i l0 l1 ) ”
  &&  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
.

Definition p054_same_chars_partial_solve_wit_4 := p054_same_chars_partial_solve_wit_4_pure -> p054_same_chars_partial_solve_wit_4_aux.

Definition p054_same_chars_partial_solve_wit_5 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i < n1)) (PreH2 : (0 <= n0)) (PreH3 : (n0 < INT_MAX)) (PreH4 : (0 <= n1)) (PreH5 : (n1 < INT_MAX)) (PreH6 : ((Zlength (l0)) = n0)) (PreH7 : ((Zlength (l1)) = n1)) (PreH8 : (problem_54_pre l0 l1 )) (PreH9 : (ascii_range l0 )) (PreH10 : (ascii_range l1 )) (PreH11 : (no_zero l0 )) (PreH12 : (no_zero l1 )) (PreH13 : (same_chars_all l0 l1 )) (PreH14 : (0 <= i)) (PreH15 : (i <= n1)) (PreH16 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (n0 + 1 )) ” 
  &&  “ (i < n1) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ” 
  &&  “ (same_chars_all l0 l1 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n1) ” 
  &&  “ (same_chars_prefix i l1 l0 ) ”
  &&  (((s1_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s1_pre i 0 (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
.

Definition p054_same_chars_partial_solve_wit_6_pure := 
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (0 <= (n0 + 1 ))) (PreH2 : (i < n1)) (PreH3 : (0 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (0 <= n1)) (PreH6 : (n1 < INT_MAX)) (PreH7 : ((Zlength (l0)) = n0)) (PreH8 : ((Zlength (l1)) = n1)) (PreH9 : (problem_54_pre l0 l1 )) (PreH10 : (ascii_range l0 )) (PreH11 : (ascii_range l1 )) (PreH12 : (no_zero l0 )) (PreH13 : (no_zero l1 )) (PreH14 : (same_chars_all l0 l1 )) (PreH15 : (0 <= i)) (PreH16 : (i <= n1)) (PreH17 : (same_chars_prefix i l1 l0 )) ,
  ((( &( "found" ) )) # Ptr  |->_)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ”
) \/
(
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (n0 <= INT_MAX)) (PreH4 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n1 >= INT_MIN)) (PreH7 : (n0 >= INT_MIN)) (PreH8 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) >= INT_MIN)) (PreH9 : (0 <= (n1 + 1 ))) (PreH10 : (0 <= (n0 + 1 ))) (PreH11 : (i < n1)) (PreH12 : (0 <= n0)) (PreH13 : (n0 < INT_MAX)) (PreH14 : (0 <= n1)) (PreH15 : (n1 < INT_MAX)) (PreH16 : ((Zlength (l0)) = n0)) (PreH17 : ((Zlength (l1)) = n1)) (PreH18 : (problem_54_pre l0 l1 )) (PreH19 : (ascii_range l0 )) (PreH20 : (ascii_range l1 )) (PreH21 : (no_zero l0 )) (PreH22 : (no_zero l1 )) (PreH23 : (same_chars_all l0 l1 )) (PreH24 : (0 <= i)) (PreH25 : (i <= n1)) (PreH26 : (same_chars_prefix i l1 l0 )) ,
  ((( &( "found" ) )) # Ptr  |->_)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ”
).

Definition p054_same_chars_partial_solve_wit_6_pure_split_goal_1 := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (i <= INT_MAX)) (PreH2 : (n1 <= INT_MAX)) (PreH3 : (n0 <= INT_MAX)) (PreH4 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) <= INT_MAX)) (PreH5 : (i >= INT_MIN)) (PreH6 : (n1 >= INT_MIN)) (PreH7 : (n0 >= INT_MIN)) (PreH8 : ((Znth i (app (l1) ((cons (0) ((@nil Z))))) 0) >= INT_MIN)) (PreH9 : (0 <= (n1 + 1 ))) (PreH10 : (0 <= (n0 + 1 ))) (PreH11 : (i < n1)) (PreH12 : (0 <= n0)) (PreH13 : (n0 < INT_MAX)) (PreH14 : (0 <= n1)) (PreH15 : (n1 < INT_MAX)) (PreH16 : ((Zlength (l0)) = n0)) (PreH17 : ((Zlength (l1)) = n1)) (PreH18 : (problem_54_pre l0 l1 )) (PreH19 : (ascii_range l0 )) (PreH20 : (ascii_range l1 )) (PreH21 : (no_zero l0 )) (PreH22 : (no_zero l1 )) (PreH23 : (same_chars_all l0 l1 )) (PreH24 : (0 <= i)) (PreH25 : (i <= n1)) (PreH26 : (same_chars_prefix i l1 l0 )) ,
  ((( &( "found" ) )) # Ptr  |->_)
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth i (app (l1) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "s0" ) )) # Ptr  |-> s0_pre)
  **  ((( &( "s1" ) )) # Ptr  |-> s1_pre)
  **  ((( &( "len0" ) )) # Int  |-> n0)
  **  ((( &( "len1" ) )) # Int  |-> n1)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ”
.

Definition p054_same_chars_partial_solve_wit_6_aux := 
forall (s1_pre: Z) (s0_pre: Z) (n1: Z) (l1: (@list Z)) (n0: Z) (l0: (@list Z)) (i: Z) (PreH1 : (0 <= (n0 + 1 ))) (PreH2 : (i < n1)) (PreH3 : (0 <= n0)) (PreH4 : (n0 < INT_MAX)) (PreH5 : (0 <= n1)) (PreH6 : (n1 < INT_MAX)) (PreH7 : ((Zlength (l0)) = n0)) (PreH8 : ((Zlength (l1)) = n1)) (PreH9 : (problem_54_pre l0 l1 )) (PreH10 : (ascii_range l0 )) (PreH11 : (ascii_range l1 )) (PreH12 : (no_zero l0 )) (PreH13 : (no_zero l1 )) (PreH14 : (same_chars_all l0 l1 )) (PreH15 : (0 <= i)) (PreH16 : (i <= n1)) (PreH17 : (same_chars_prefix i l1 l0 )) ,
  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l0) (0)) <> 0)) ” 
  &&  “ (0 <= (n1 + 1 )) ” 
  &&  “ (0 <= (n0 + 1 )) ” 
  &&  “ (i < n1) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= n1) ” 
  &&  “ (n1 < INT_MAX) ” 
  &&  “ ((Zlength (l0)) = n0) ” 
  &&  “ ((Zlength (l1)) = n1) ” 
  &&  “ (problem_54_pre l0 l1 ) ” 
  &&  “ (ascii_range l0 ) ” 
  &&  “ (ascii_range l1 ) ” 
  &&  “ (no_zero l0 ) ” 
  &&  “ (no_zero l1 ) ” 
  &&  “ (same_chars_all l0 l1 ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n1) ” 
  &&  “ (same_chars_prefix i l1 l0 ) ”
  &&  (CharArray.full s0_pre (n0 + 1 ) (app (l0) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full s1_pre (n1 + 1 ) (app (l1) ((cons (0) ((@nil Z))))) )
.

Definition p054_same_chars_partial_solve_wit_6 := p054_same_chars_partial_solve_wit_6_pure -> p054_same_chars_partial_solve_wit_6_aux.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p054_same_chars_safety_wit_1 : p054_same_chars_safety_wit_1.
Axiom proof_of_p054_same_chars_safety_wit_2 : p054_same_chars_safety_wit_2.
Axiom proof_of_p054_same_chars_safety_wit_3 : p054_same_chars_safety_wit_3.
Axiom proof_of_p054_same_chars_safety_wit_4 : p054_same_chars_safety_wit_4.
Axiom proof_of_p054_same_chars_safety_wit_5 : p054_same_chars_safety_wit_5.
Axiom proof_of_p054_same_chars_safety_wit_6 : p054_same_chars_safety_wit_6.
Axiom proof_of_p054_same_chars_safety_wit_7 : p054_same_chars_safety_wit_7.
Axiom proof_of_p054_same_chars_safety_wit_8 : p054_same_chars_safety_wit_8.
Axiom proof_of_p054_same_chars_safety_wit_9 : p054_same_chars_safety_wit_9.
Axiom proof_of_p054_same_chars_safety_wit_10 : p054_same_chars_safety_wit_10.
Axiom proof_of_p054_same_chars_safety_wit_11 : p054_same_chars_safety_wit_11.
Axiom proof_of_p054_same_chars_safety_wit_12 : p054_same_chars_safety_wit_12.
Axiom proof_of_p054_same_chars_safety_wit_13 : p054_same_chars_safety_wit_13.
Axiom proof_of_p054_same_chars_safety_wit_14 : p054_same_chars_safety_wit_14.
Axiom proof_of_p054_same_chars_safety_wit_15 : p054_same_chars_safety_wit_15.
Axiom proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Axiom proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Axiom proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Axiom proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Axiom proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Axiom proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Axiom proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Axiom proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Axiom proof_of_p054_same_chars_partial_solve_wit_1 : p054_same_chars_partial_solve_wit_1.
Axiom proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Axiom proof_of_p054_same_chars_partial_solve_wit_2 : p054_same_chars_partial_solve_wit_2.
Axiom proof_of_p054_same_chars_partial_solve_wit_3 : p054_same_chars_partial_solve_wit_3.
Axiom proof_of_p054_same_chars_partial_solve_wit_4_pure : p054_same_chars_partial_solve_wit_4_pure.
Axiom proof_of_p054_same_chars_partial_solve_wit_4 : p054_same_chars_partial_solve_wit_4.
Axiom proof_of_p054_same_chars_partial_solve_wit_5 : p054_same_chars_partial_solve_wit_5.
Axiom proof_of_p054_same_chars_partial_solve_wit_6_pure : p054_same_chars_partial_solve_wit_6_pure.
Axiom proof_of_p054_same_chars_partial_solve_wit_6 : p054_same_chars_partial_solve_wit_6.

End VC_Correct.
