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
Require Import p064_vowels_count.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p064_vowels_count -----*)

Definition p064_vowels_count_safety_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "count" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p064_vowels_count_safety_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "count" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p064_vowels_count_safety_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_64_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= count)) (PreH11 : (count <= i)) (PreH12 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p064_vowels_count_safety_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p064_vowels_count_safety_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p064_vowels_count_safety_wit_6 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p064_vowels_count_safety_wit_7 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_64_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= count)) (PreH15 : (count <= i)) (PreH16 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p064_vowels_count_safety_wit_8 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_64_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= count)) (PreH16 : (count <= i)) (PreH17 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p064_vowels_count_safety_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_64_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= count)) (PreH17 : (count <= i)) (PreH18 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p064_vowels_count_safety_wit_10 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH8 : (i < len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_64_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= count)) (PreH18 : (count <= i)) (PreH19 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p064_vowels_count_safety_wit_11 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_64_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= count)) (PreH19 : (count <= i)) (PreH20 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p064_vowels_count_safety_wit_12 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH10 : (i < len)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_64_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= count)) (PreH20 : (count <= i)) (PreH21 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p064_vowels_count_safety_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH10 : (i < len)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_64_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= count)) (PreH20 : (count <= i)) (PreH21 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_14 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH10 : (i < len)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_64_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= count)) (PreH20 : (count <= i)) (PreH21 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_15 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH8 : (i < len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_64_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= count)) (PreH18 : (count <= i)) (PreH19 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_16 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH8 : (i < len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_64_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= count)) (PreH18 : (count <= i)) (PreH19 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_17 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_64_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= count)) (PreH16 : (count <= i)) (PreH17 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_18 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_64_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= count)) (PreH16 : (count <= i)) (PreH17 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_19 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_20 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_21 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_22 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_23 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_24 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_25 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_64_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= count)) (PreH15 : (count <= i)) (PreH16 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_26 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_64_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= count)) (PreH15 : (count <= i)) (PreH16 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_27 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_64_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= count)) (PreH17 : (count <= i)) (PreH18 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_28 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_64_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= count)) (PreH17 : (count <= i)) (PreH18 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_29 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_64_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= count)) (PreH19 : (count <= i)) (PreH20 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_30 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_64_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= count)) (PreH19 : (count <= i)) (PreH20 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_31 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_32 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_33 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH10 : (i < len)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_64_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= count)) (PreH20 : (count <= i)) (PreH21 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_34 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH8 : (i < len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_64_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= count)) (PreH18 : (count <= i)) (PreH19 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_35 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_64_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= count)) (PreH16 : (count <= i)) (PreH17 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_36 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_37 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_38 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_39 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_64_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= count)) (PreH15 : (count <= i)) (PreH16 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_40 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_64_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= count)) (PreH17 : (count <= i)) (PreH18 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_41 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_64_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= count)) (PreH19 : (count <= i)) (PreH20 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_42 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> (count + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_43 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p064_vowels_count_safety_wit_44 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_64_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= count)) (PreH11 : (count <= i)) (PreH12 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p064_vowels_count_safety_wit_45 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (len > 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((len - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len - 1 )) ”
.

Definition p064_vowels_count_safety_wit_46 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (len > 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_47 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (len > 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (121 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 121) ”
.

Definition p064_vowels_count_safety_wit_48 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((len - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len - 1 )) ”
.

Definition p064_vowels_count_safety_wit_49 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_50 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (89 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 89) ”
.

Definition p064_vowels_count_safety_wit_51 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_52 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_safety_wit_53 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p064_vowels_count_safety_wit_54 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "count" ) )) # Int  |-> count)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p064_vowels_count_entail_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (count_regular_vowels_upto (0) (l))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (0 = (count_regular_vowels_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (0 = (count_regular_vowels_upto (0) (l)))
.

Definition p064_vowels_count_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p064_vowels_count_entail_wit_2_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH10 : (i < len)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_64_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= count)) (PreH20 : (count <= i)) (PreH21 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH10 : (i < len)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_64_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= count)) (PreH20 : (count <= i)) (PreH21 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH10 : (i < len)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_64_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= count)) (PreH20 : (count <= i)) (PreH21 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH8 : (i < len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_64_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= count)) (PreH18 : (count <= i)) (PreH19 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH8 : (i < len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_64_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= count)) (PreH18 : (count <= i)) (PreH19 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH8 : (i < len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_64_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= count)) (PreH18 : (count <= i)) (PreH19 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_3 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_64_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= count)) (PreH16 : (count <= i)) (PreH17 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_64_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= count)) (PreH16 : (count <= i)) (PreH17 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_64_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= count)) (PreH16 : (count <= i)) (PreH17 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_4 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_5 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_6 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_7 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_64_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= count)) (PreH15 : (count <= i)) (PreH16 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_64_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= count)) (PreH15 : (count <= i)) (PreH16 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_64_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= count)) (PreH15 : (count <= i)) (PreH16 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_8 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_64_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= count)) (PreH17 : (count <= i)) (PreH18 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_64_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= count)) (PreH17 : (count <= i)) (PreH18 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_8_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_64_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= count)) (PreH17 : (count <= i)) (PreH18 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_9 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_64_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= count)) (PreH19 : (count <= i)) (PreH20 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_64_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= count)) (PreH19 : (count <= i)) (PreH20 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_9_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_64_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= count)) (PreH19 : (count <= i)) (PreH20 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_10 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= (i + 1 )) ” 
  &&  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_10_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  ((count + 1 ) = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_entail_wit_2_11 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= (i + 1 )) ” 
  &&  “ (count = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ (count = (count_regular_vowels_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p064_vowels_count_entail_wit_2_11_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH11 : (i < len)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_64_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : (0 <= count)) (PreH21 : (count <= i)) (PreH22 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (count = (count_regular_vowels_upto ((i + 1 )) (l)))
.

Definition p064_vowels_count_return_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_64_spec l (count + 1 ) ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ (problem_64_spec l (count + 1 ) ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p064_vowels_count_return_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (problem_64_spec l (count + 1 ) )
.

Definition p064_vowels_count_return_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p064_vowels_count_return_wit_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_64_spec l (count + 1 ) ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ (problem_64_spec l (count + 1 ) ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p064_vowels_count_return_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (problem_64_spec l (count + 1 ) )
.

Definition p064_vowels_count_return_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p064_vowels_count_return_wit_3 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (len <= 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_64_spec l count ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (len <= 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ (problem_64_spec l count ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p064_vowels_count_return_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (len <= 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (problem_64_spec l count )
.

Definition p064_vowels_count_return_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (len <= 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p064_vowels_count_return_wit_4 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_64_spec l count ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  TT && emp 
|--
  “ (problem_64_spec l count ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p064_vowels_count_return_wit_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (problem_64_spec l count )
.

Definition p064_vowels_count_return_wit_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 89)) (PreH2 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH3 : (len > 0)) (PreH4 : (i >= len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p064_vowels_count_partial_solve_wit_1_pure := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_64_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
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
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_64_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p064_vowels_count_partial_solve_wit_1_pure_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_64_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p064_vowels_count_partial_solve_wit_1_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_64_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_1 := p064_vowels_count_partial_solve_wit_1_pure -> p064_vowels_count_partial_solve_wit_1_aux.

Definition p064_vowels_count_partial_solve_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_64_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= count)) (PreH11 : (count <= i)) (PreH12 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_64_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= count)) (PreH14 : (count <= i)) (PreH15 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_6 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_64_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= count)) (PreH15 : (count <= i)) (PreH16 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_7 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_64_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= count)) (PreH16 : (count <= i)) (PreH17 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_8 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_64_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= count)) (PreH17 : (count <= i)) (PreH18 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH8 : (i < len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_64_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= count)) (PreH18 : (count <= i)) (PreH19 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_10 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH9 : (i < len)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_64_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= count)) (PreH19 : (count <= i)) (PreH20 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_11 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH10 : (i < len)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_64_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= count)) (PreH20 : (count <= i)) (PreH21 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_12 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : (len > 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_64_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= count)) (PreH12 : (count <= i)) (PreH13 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (len > 0) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + ((len - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre (len - 1 ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p064_vowels_count_partial_solve_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (count: Z) (i: Z) (PreH1 : ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121)) (PreH2 : (len > 0)) (PreH3 : (i >= len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_64_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= count)) (PreH13 : (count <= i)) (PreH14 : (count = (count_regular_vowels_upto (i) (l)))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 121) ” 
  &&  “ (len > 0) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_64_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= count) ” 
  &&  “ (count <= i) ” 
  &&  “ (count = (count_regular_vowels_upto (i) (l))) ”
  &&  (((s_pre + ((len - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre (len - 1 ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p064_vowels_count_safety_wit_1 : p064_vowels_count_safety_wit_1.
Axiom proof_of_p064_vowels_count_safety_wit_2 : p064_vowels_count_safety_wit_2.
Axiom proof_of_p064_vowels_count_safety_wit_3 : p064_vowels_count_safety_wit_3.
Axiom proof_of_p064_vowels_count_safety_wit_4 : p064_vowels_count_safety_wit_4.
Axiom proof_of_p064_vowels_count_safety_wit_5 : p064_vowels_count_safety_wit_5.
Axiom proof_of_p064_vowels_count_safety_wit_6 : p064_vowels_count_safety_wit_6.
Axiom proof_of_p064_vowels_count_safety_wit_7 : p064_vowels_count_safety_wit_7.
Axiom proof_of_p064_vowels_count_safety_wit_8 : p064_vowels_count_safety_wit_8.
Axiom proof_of_p064_vowels_count_safety_wit_9 : p064_vowels_count_safety_wit_9.
Axiom proof_of_p064_vowels_count_safety_wit_10 : p064_vowels_count_safety_wit_10.
Axiom proof_of_p064_vowels_count_safety_wit_11 : p064_vowels_count_safety_wit_11.
Axiom proof_of_p064_vowels_count_safety_wit_12 : p064_vowels_count_safety_wit_12.
Axiom proof_of_p064_vowels_count_safety_wit_13 : p064_vowels_count_safety_wit_13.
Axiom proof_of_p064_vowels_count_safety_wit_14 : p064_vowels_count_safety_wit_14.
Axiom proof_of_p064_vowels_count_safety_wit_15 : p064_vowels_count_safety_wit_15.
Axiom proof_of_p064_vowels_count_safety_wit_16 : p064_vowels_count_safety_wit_16.
Axiom proof_of_p064_vowels_count_safety_wit_17 : p064_vowels_count_safety_wit_17.
Axiom proof_of_p064_vowels_count_safety_wit_18 : p064_vowels_count_safety_wit_18.
Axiom proof_of_p064_vowels_count_safety_wit_19 : p064_vowels_count_safety_wit_19.
Axiom proof_of_p064_vowels_count_safety_wit_20 : p064_vowels_count_safety_wit_20.
Axiom proof_of_p064_vowels_count_safety_wit_21 : p064_vowels_count_safety_wit_21.
Axiom proof_of_p064_vowels_count_safety_wit_22 : p064_vowels_count_safety_wit_22.
Axiom proof_of_p064_vowels_count_safety_wit_23 : p064_vowels_count_safety_wit_23.
Axiom proof_of_p064_vowels_count_safety_wit_24 : p064_vowels_count_safety_wit_24.
Axiom proof_of_p064_vowels_count_safety_wit_25 : p064_vowels_count_safety_wit_25.
Axiom proof_of_p064_vowels_count_safety_wit_26 : p064_vowels_count_safety_wit_26.
Axiom proof_of_p064_vowels_count_safety_wit_27 : p064_vowels_count_safety_wit_27.
Axiom proof_of_p064_vowels_count_safety_wit_28 : p064_vowels_count_safety_wit_28.
Axiom proof_of_p064_vowels_count_safety_wit_29 : p064_vowels_count_safety_wit_29.
Axiom proof_of_p064_vowels_count_safety_wit_30 : p064_vowels_count_safety_wit_30.
Axiom proof_of_p064_vowels_count_safety_wit_31 : p064_vowels_count_safety_wit_31.
Axiom proof_of_p064_vowels_count_safety_wit_32 : p064_vowels_count_safety_wit_32.
Axiom proof_of_p064_vowels_count_safety_wit_33 : p064_vowels_count_safety_wit_33.
Axiom proof_of_p064_vowels_count_safety_wit_34 : p064_vowels_count_safety_wit_34.
Axiom proof_of_p064_vowels_count_safety_wit_35 : p064_vowels_count_safety_wit_35.
Axiom proof_of_p064_vowels_count_safety_wit_36 : p064_vowels_count_safety_wit_36.
Axiom proof_of_p064_vowels_count_safety_wit_37 : p064_vowels_count_safety_wit_37.
Axiom proof_of_p064_vowels_count_safety_wit_38 : p064_vowels_count_safety_wit_38.
Axiom proof_of_p064_vowels_count_safety_wit_39 : p064_vowels_count_safety_wit_39.
Axiom proof_of_p064_vowels_count_safety_wit_40 : p064_vowels_count_safety_wit_40.
Axiom proof_of_p064_vowels_count_safety_wit_41 : p064_vowels_count_safety_wit_41.
Axiom proof_of_p064_vowels_count_safety_wit_42 : p064_vowels_count_safety_wit_42.
Axiom proof_of_p064_vowels_count_safety_wit_43 : p064_vowels_count_safety_wit_43.
Axiom proof_of_p064_vowels_count_safety_wit_44 : p064_vowels_count_safety_wit_44.
Axiom proof_of_p064_vowels_count_safety_wit_45 : p064_vowels_count_safety_wit_45.
Axiom proof_of_p064_vowels_count_safety_wit_46 : p064_vowels_count_safety_wit_46.
Axiom proof_of_p064_vowels_count_safety_wit_47 : p064_vowels_count_safety_wit_47.
Axiom proof_of_p064_vowels_count_safety_wit_48 : p064_vowels_count_safety_wit_48.
Axiom proof_of_p064_vowels_count_safety_wit_49 : p064_vowels_count_safety_wit_49.
Axiom proof_of_p064_vowels_count_safety_wit_50 : p064_vowels_count_safety_wit_50.
Axiom proof_of_p064_vowels_count_safety_wit_51 : p064_vowels_count_safety_wit_51.
Axiom proof_of_p064_vowels_count_safety_wit_52 : p064_vowels_count_safety_wit_52.
Axiom proof_of_p064_vowels_count_safety_wit_53 : p064_vowels_count_safety_wit_53.
Axiom proof_of_p064_vowels_count_safety_wit_54 : p064_vowels_count_safety_wit_54.
Axiom proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Axiom proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Axiom proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Axiom proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Axiom proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Axiom proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Axiom proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Axiom proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Axiom proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Axiom proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Axiom proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Axiom proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Axiom proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Axiom proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Axiom proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Axiom proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Axiom proof_of_p064_vowels_count_partial_solve_wit_1_pure : p064_vowels_count_partial_solve_wit_1_pure.
Axiom proof_of_p064_vowels_count_partial_solve_wit_1 : p064_vowels_count_partial_solve_wit_1.
Axiom proof_of_p064_vowels_count_partial_solve_wit_2 : p064_vowels_count_partial_solve_wit_2.
Axiom proof_of_p064_vowels_count_partial_solve_wit_3 : p064_vowels_count_partial_solve_wit_3.
Axiom proof_of_p064_vowels_count_partial_solve_wit_4 : p064_vowels_count_partial_solve_wit_4.
Axiom proof_of_p064_vowels_count_partial_solve_wit_5 : p064_vowels_count_partial_solve_wit_5.
Axiom proof_of_p064_vowels_count_partial_solve_wit_6 : p064_vowels_count_partial_solve_wit_6.
Axiom proof_of_p064_vowels_count_partial_solve_wit_7 : p064_vowels_count_partial_solve_wit_7.
Axiom proof_of_p064_vowels_count_partial_solve_wit_8 : p064_vowels_count_partial_solve_wit_8.
Axiom proof_of_p064_vowels_count_partial_solve_wit_9 : p064_vowels_count_partial_solve_wit_9.
Axiom proof_of_p064_vowels_count_partial_solve_wit_10 : p064_vowels_count_partial_solve_wit_10.
Axiom proof_of_p064_vowels_count_partial_solve_wit_11 : p064_vowels_count_partial_solve_wit_11.
Axiom proof_of_p064_vowels_count_partial_solve_wit_12 : p064_vowels_count_partial_solve_wit_12.
Axiom proof_of_p064_vowels_count_partial_solve_wit_13 : p064_vowels_count_partial_solve_wit_13.

End VC_Correct.
