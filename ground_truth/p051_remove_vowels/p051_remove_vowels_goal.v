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
Require Import p051_remove_vowels.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p051_remove_vowels -----*)

Definition p051_remove_vowels_safety_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p051_remove_vowels_safety_wit_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p051_remove_vowels_safety_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p051_remove_vowels_safety_wit_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_51_pre l )) (PreH4 : (char_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : ((Zlength (out_l)) = j)) (PreH11 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p051_remove_vowels_safety_wit_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : ((Zlength (out_l)) = j)) (PreH12 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p051_remove_vowels_safety_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_51_pre l )) (PreH6 : (char_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= j)) (PreH11 : (j <= i)) (PreH12 : ((Zlength (out_l)) = j)) (PreH13 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p051_remove_vowels_safety_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : ((Zlength (out_l)) = j)) (PreH14 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p051_remove_vowels_safety_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_51_pre l )) (PreH8 : (char_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : ((Zlength (out_l)) = j)) (PreH15 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p051_remove_vowels_safety_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : ((Zlength (out_l)) = j)) (PreH16 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p051_remove_vowels_safety_wit_11 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_51_pre l )) (PreH10 : (char_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : ((Zlength (out_l)) = j)) (PreH17 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p051_remove_vowels_safety_wit_12 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_51_pre l )) (PreH11 : (char_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= j)) (PreH16 : (j <= i)) (PreH17 : ((Zlength (out_l)) = j)) (PreH18 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p051_remove_vowels_safety_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_51_pre l )) (PreH12 : (char_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= j)) (PreH17 : (j <= i)) (PreH18 : ((Zlength (out_l)) = j)) (PreH19 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p051_remove_vowels_safety_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_51_pre l )) (PreH13 : (char_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= j)) (PreH18 : (j <= i)) (PreH19 : ((Zlength (out_l)) = j)) (PreH20 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p051_remove_vowels_safety_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_51_pre l )) (PreH15 : (char_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= j)) (PreH20 : (j <= i)) (PreH21 : ((Zlength (out_l)) = j)) (PreH22 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full out (j + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (j + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_51_pre l )) (PreH15 : (char_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= j)) (PreH20 : (j <= i)) (PreH21 : ((Zlength (out_l)) = j)) (PreH22 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full out (j + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (j + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p051_remove_vowels_safety_wit_17 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_51_pre l )) (PreH13 : (char_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= j)) (PreH18 : (j <= i)) (PreH19 : ((Zlength (out_l)) = j)) (PreH20 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_18 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_51_pre l )) (PreH11 : (char_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= j)) (PreH16 : (j <= i)) (PreH17 : ((Zlength (out_l)) = j)) (PreH18 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_19 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : ((Zlength (out_l)) = j)) (PreH16 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_20 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : ((Zlength (out_l)) = j)) (PreH14 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_21 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : ((Zlength (out_l)) = j)) (PreH12 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_22 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_51_pre l )) (PreH6 : (char_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= j)) (PreH11 : (j <= i)) (PreH12 : ((Zlength (out_l)) = j)) (PreH13 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_23 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_51_pre l )) (PreH8 : (char_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : ((Zlength (out_l)) = j)) (PreH15 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_24 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_51_pre l )) (PreH10 : (char_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : ((Zlength (out_l)) = j)) (PreH17 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_25 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_51_pre l )) (PreH12 : (char_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= j)) (PreH17 : (j <= i)) (PreH18 : ((Zlength (out_l)) = j)) (PreH19 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_26 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_51_pre l )) (PreH14 : (char_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= j)) (PreH19 : (j <= i)) (PreH20 : ((Zlength (out_l)) = j)) (PreH21 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_27 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_51_pre l )) (PreH15 : (char_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= j)) (PreH20 : (j <= i)) (PreH21 : ((Zlength (out_l)) = j)) (PreH22 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full out (j + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (j + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p051_remove_vowels_safety_wit_28 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_51_pre l )) (PreH4 : (char_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : ((Zlength (out_l)) = j)) (PreH11 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p051_remove_vowels_entail_wit_1 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ (out_l = (remove_vowels_prefix (0) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) ((@nil Z)) (0)) <> 0)) ” 
  &&  “ ((@nil Z) = (remove_vowels_prefix (0) (l))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
).

Definition p051_remove_vowels_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) ((@nil Z)) (0)) <> 0)) ”
.

Definition p051_remove_vowels_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ ((@nil Z) = (remove_vowels_prefix (0) (l))) ”
.

Definition p051_remove_vowels_entail_wit_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition p051_remove_vowels_entail_wit_1_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p051_remove_vowels_entail_wit_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  (CharArray.undef_full retval (len + 1 ) )
.

Definition p051_remove_vowels_entail_wit_2_1 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_51_pre l )) (PreH13 : (char_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= j)) (PreH18 : (j <= i)) (PreH19 : ((Zlength (out_l_2)) = j)) (PreH20 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_51_pre l )) (PreH13 : (char_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= j)) (PreH18 : (j <= i)) (PreH19 : ((Zlength (out_l_2)) = j)) (PreH20 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_51_pre l )) (PreH13 : (char_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= j)) (PreH18 : (j <= i)) (PreH19 : ((Zlength (out_l_2)) = j)) (PreH20 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_51_pre l )) (PreH13 : (char_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : (0 <= j)) (PreH18 : (j <= i)) (PreH19 : ((Zlength (out_l_2)) = j)) (PreH20 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_2 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_51_pre l )) (PreH11 : (char_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= j)) (PreH16 : (j <= i)) (PreH17 : ((Zlength (out_l_2)) = j)) (PreH18 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_51_pre l )) (PreH11 : (char_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= j)) (PreH16 : (j <= i)) (PreH17 : ((Zlength (out_l_2)) = j)) (PreH18 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_51_pre l )) (PreH11 : (char_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= j)) (PreH16 : (j <= i)) (PreH17 : ((Zlength (out_l_2)) = j)) (PreH18 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_51_pre l )) (PreH11 : (char_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= j)) (PreH16 : (j <= i)) (PreH17 : ((Zlength (out_l_2)) = j)) (PreH18 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_3 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : ((Zlength (out_l_2)) = j)) (PreH16 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : ((Zlength (out_l_2)) = j)) (PreH16 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : ((Zlength (out_l_2)) = j)) (PreH16 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_51_pre l )) (PreH9 : (char_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= j)) (PreH14 : (j <= i)) (PreH15 : ((Zlength (out_l_2)) = j)) (PreH16 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_4 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : ((Zlength (out_l_2)) = j)) (PreH14 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : ((Zlength (out_l_2)) = j)) (PreH14 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : ((Zlength (out_l_2)) = j)) (PreH14 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= j)) (PreH12 : (j <= i)) (PreH13 : ((Zlength (out_l_2)) = j)) (PreH14 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_5 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : ((Zlength (out_l_2)) = j)) (PreH12 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : ((Zlength (out_l_2)) = j)) (PreH12 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : ((Zlength (out_l_2)) = j)) (PreH12 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_5_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : ((Zlength (out_l_2)) = j)) (PreH12 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_6 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_51_pre l )) (PreH6 : (char_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= j)) (PreH11 : (j <= i)) (PreH12 : ((Zlength (out_l_2)) = j)) (PreH13 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_51_pre l )) (PreH6 : (char_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= j)) (PreH11 : (j <= i)) (PreH12 : ((Zlength (out_l_2)) = j)) (PreH13 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_51_pre l )) (PreH6 : (char_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= j)) (PreH11 : (j <= i)) (PreH12 : ((Zlength (out_l_2)) = j)) (PreH13 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_6_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_51_pre l )) (PreH6 : (char_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= j)) (PreH11 : (j <= i)) (PreH12 : ((Zlength (out_l_2)) = j)) (PreH13 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_7 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_51_pre l )) (PreH8 : (char_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : ((Zlength (out_l_2)) = j)) (PreH15 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_51_pre l )) (PreH8 : (char_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : ((Zlength (out_l_2)) = j)) (PreH15 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_51_pre l )) (PreH8 : (char_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : ((Zlength (out_l_2)) = j)) (PreH15 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_7_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_51_pre l )) (PreH8 : (char_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= j)) (PreH13 : (j <= i)) (PreH14 : ((Zlength (out_l_2)) = j)) (PreH15 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_8 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_51_pre l )) (PreH10 : (char_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : ((Zlength (out_l_2)) = j)) (PreH17 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_51_pre l )) (PreH10 : (char_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : ((Zlength (out_l_2)) = j)) (PreH17 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_8_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_51_pre l )) (PreH10 : (char_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : ((Zlength (out_l_2)) = j)) (PreH17 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_8_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_51_pre l )) (PreH10 : (char_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= j)) (PreH15 : (j <= i)) (PreH16 : ((Zlength (out_l_2)) = j)) (PreH17 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_9 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_51_pre l )) (PreH12 : (char_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= j)) (PreH17 : (j <= i)) (PreH18 : ((Zlength (out_l_2)) = j)) (PreH19 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_51_pre l )) (PreH12 : (char_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= j)) (PreH17 : (j <= i)) (PreH18 : ((Zlength (out_l_2)) = j)) (PreH19 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_9_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_51_pre l )) (PreH12 : (char_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= j)) (PreH17 : (j <= i)) (PreH18 : ((Zlength (out_l_2)) = j)) (PreH19 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_9_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_51_pre l )) (PreH12 : (char_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= j)) (PreH17 : (j <= i)) (PreH18 : ((Zlength (out_l_2)) = j)) (PreH19 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_10 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_51_pre l )) (PreH14 : (char_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= j)) (PreH19 : (j <= i)) (PreH20 : ((Zlength (out_l_2)) = j)) (PreH21 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l_2 )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_51_pre l )) (PreH14 : (char_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= j)) (PreH19 : (j <= i)) (PreH20 : ((Zlength (out_l_2)) = j)) (PreH21 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j) ” 
  &&  “ (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_10_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_51_pre l )) (PreH14 : (char_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= j)) (PreH19 : (j <= i)) (PreH20 : ((Zlength (out_l_2)) = j)) (PreH21 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = j)
.

Definition p051_remove_vowels_entail_wit_2_10_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_51_pre l )) (PreH14 : (char_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= j)) (PreH19 : (j <= i)) (PreH20 : ((Zlength (out_l_2)) = j)) (PreH21 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (out_l_2 = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_entail_wit_2_11 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_51_pre l )) (PreH15 : (char_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= j)) (PreH20 : (j <= i)) (PreH21 : ((Zlength (out_l_2)) = j)) (PreH22 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  (CharArray.full out (j + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (j + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= (i + 1 )) ” 
  &&  “ ((Zlength (out_l)) = (j + 1 )) ” 
  &&  “ (out_l = (remove_vowels_prefix ((i + 1 )) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (j + 1 ))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (j + 1 ) out_l )
  **  (CharArray.undef_seg out (j + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_51_pre l )) (PreH15 : (char_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= j)) (PreH20 : (j <= i)) (PreH21 : ((Zlength (out_l_2)) = j)) (PreH22 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  TT && emp 
|--
  “ ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = (j + 1 )) ” 
  &&  “ ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (remove_vowels_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p051_remove_vowels_entail_wit_2_11_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_51_pre l )) (PreH15 : (char_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= j)) (PreH20 : (j <= i)) (PreH21 : ((Zlength (out_l_2)) = j)) (PreH22 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((Zlength ((remove_vowels_prefix ((i + 1 )) (l)))) = (j + 1 ))
.

Definition p051_remove_vowels_entail_wit_2_11_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_51_pre l )) (PreH15 : (char_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : (0 <= j)) (PreH20 : (j <= i)) (PreH21 : ((Zlength (out_l_2)) = j)) (PreH22 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l_2) (0)) <> 0))) ,
  ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (remove_vowels_prefix ((i + 1 )) (l)))
.

Definition p051_remove_vowels_return_wit_1 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= j)) (PreH10 : (j <= i)) (PreH11 : ((Zlength (out_l_2)) = j)) (PreH12 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH13 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < j)) -> ((Znth (k_4) (out_l_2) (0)) <> 0))) ,
  (CharArray.full out (j + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (j + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_51_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (j: Z) (i: Z) (PreH1 : (0 <= (j + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_51_pre l )) (PreH6 : (char_range l )) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= j)) (PreH11 : (j <= i)) (PreH12 : ((Zlength (out_l_2)) = j)) (PreH13 : (out_l_2 = (remove_vowels_prefix (i) (l)))) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < j)) -> ((Znth (k_4) (out_l_2) (0)) <> 0))) ,
  (CharArray.full out (j + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (j + 1 ) (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= len) ” 
  &&  “ (problem_51_spec l out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((Zlength (out_l)) + 1 ) (len + 1 ) )
).

Definition p051_remove_vowels_partial_solve_wit_1_pure := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_51_pre l )) (PreH8 : (char_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p051_remove_vowels_partial_solve_wit_1_pure_split_goal_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_51_pre l )) (PreH8 : (char_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p051_remove_vowels_partial_solve_wit_1_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_51_pre l )) (PreH5 : (char_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p051_remove_vowels_partial_solve_wit_1 := p051_remove_vowels_partial_solve_wit_1_pure -> p051_remove_vowels_partial_solve_wit_1_aux.

Definition p051_remove_vowels_partial_solve_wit_2_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p051_remove_vowels_partial_solve_wit_2_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_51_pre l )) (PreH7 : (char_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p051_remove_vowels_partial_solve_wit_2 := p051_remove_vowels_partial_solve_wit_2_pure -> p051_remove_vowels_partial_solve_wit_2_aux.

Definition p051_remove_vowels_partial_solve_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_51_pre l )) (PreH4 : (char_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : ((Zlength (out_l)) = j)) (PreH11 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix (i) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (((text_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i text_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
.

Definition p051_remove_vowels_partial_solve_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_51_pre l )) (PreH14 : (char_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : (0 <= j)) (PreH19 : (j <= i)) (PreH20 : ((Zlength (out_l)) = j)) (PreH21 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix (i) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (((out + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out j j (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
.

Definition p051_remove_vowels_partial_solve_wit_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (j: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_51_pre l )) (PreH4 : (char_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= j)) (PreH9 : (j <= i)) (PreH10 : ((Zlength (out_l)) = j)) (PreH11 : (out_l = (remove_vowels_prefix (i) (l)))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
  **  (CharArray.undef_seg out j (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_51_pre l ) ” 
  &&  “ (char_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= i) ” 
  &&  “ ((Zlength (out_l)) = j) ” 
  &&  “ (out_l = (remove_vowels_prefix (i) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < j)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ”
  &&  (((out + (j * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out j j (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out j out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p051_remove_vowels_safety_wit_1 : p051_remove_vowels_safety_wit_1.
Axiom proof_of_p051_remove_vowels_safety_wit_2 : p051_remove_vowels_safety_wit_2.
Axiom proof_of_p051_remove_vowels_safety_wit_3 : p051_remove_vowels_safety_wit_3.
Axiom proof_of_p051_remove_vowels_safety_wit_4 : p051_remove_vowels_safety_wit_4.
Axiom proof_of_p051_remove_vowels_safety_wit_5 : p051_remove_vowels_safety_wit_5.
Axiom proof_of_p051_remove_vowels_safety_wit_6 : p051_remove_vowels_safety_wit_6.
Axiom proof_of_p051_remove_vowels_safety_wit_7 : p051_remove_vowels_safety_wit_7.
Axiom proof_of_p051_remove_vowels_safety_wit_8 : p051_remove_vowels_safety_wit_8.
Axiom proof_of_p051_remove_vowels_safety_wit_9 : p051_remove_vowels_safety_wit_9.
Axiom proof_of_p051_remove_vowels_safety_wit_10 : p051_remove_vowels_safety_wit_10.
Axiom proof_of_p051_remove_vowels_safety_wit_11 : p051_remove_vowels_safety_wit_11.
Axiom proof_of_p051_remove_vowels_safety_wit_12 : p051_remove_vowels_safety_wit_12.
Axiom proof_of_p051_remove_vowels_safety_wit_13 : p051_remove_vowels_safety_wit_13.
Axiom proof_of_p051_remove_vowels_safety_wit_14 : p051_remove_vowels_safety_wit_14.
Axiom proof_of_p051_remove_vowels_safety_wit_15 : p051_remove_vowels_safety_wit_15.
Axiom proof_of_p051_remove_vowels_safety_wit_16 : p051_remove_vowels_safety_wit_16.
Axiom proof_of_p051_remove_vowels_safety_wit_17 : p051_remove_vowels_safety_wit_17.
Axiom proof_of_p051_remove_vowels_safety_wit_18 : p051_remove_vowels_safety_wit_18.
Axiom proof_of_p051_remove_vowels_safety_wit_19 : p051_remove_vowels_safety_wit_19.
Axiom proof_of_p051_remove_vowels_safety_wit_20 : p051_remove_vowels_safety_wit_20.
Axiom proof_of_p051_remove_vowels_safety_wit_21 : p051_remove_vowels_safety_wit_21.
Axiom proof_of_p051_remove_vowels_safety_wit_22 : p051_remove_vowels_safety_wit_22.
Axiom proof_of_p051_remove_vowels_safety_wit_23 : p051_remove_vowels_safety_wit_23.
Axiom proof_of_p051_remove_vowels_safety_wit_24 : p051_remove_vowels_safety_wit_24.
Axiom proof_of_p051_remove_vowels_safety_wit_25 : p051_remove_vowels_safety_wit_25.
Axiom proof_of_p051_remove_vowels_safety_wit_26 : p051_remove_vowels_safety_wit_26.
Axiom proof_of_p051_remove_vowels_safety_wit_27 : p051_remove_vowels_safety_wit_27.
Axiom proof_of_p051_remove_vowels_safety_wit_28 : p051_remove_vowels_safety_wit_28.
Axiom proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Axiom proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Axiom proof_of_p051_remove_vowels_entail_wit_2_2 : p051_remove_vowels_entail_wit_2_2.
Axiom proof_of_p051_remove_vowels_entail_wit_2_3 : p051_remove_vowels_entail_wit_2_3.
Axiom proof_of_p051_remove_vowels_entail_wit_2_4 : p051_remove_vowels_entail_wit_2_4.
Axiom proof_of_p051_remove_vowels_entail_wit_2_5 : p051_remove_vowels_entail_wit_2_5.
Axiom proof_of_p051_remove_vowels_entail_wit_2_6 : p051_remove_vowels_entail_wit_2_6.
Axiom proof_of_p051_remove_vowels_entail_wit_2_7 : p051_remove_vowels_entail_wit_2_7.
Axiom proof_of_p051_remove_vowels_entail_wit_2_8 : p051_remove_vowels_entail_wit_2_8.
Axiom proof_of_p051_remove_vowels_entail_wit_2_9 : p051_remove_vowels_entail_wit_2_9.
Axiom proof_of_p051_remove_vowels_entail_wit_2_10 : p051_remove_vowels_entail_wit_2_10.
Axiom proof_of_p051_remove_vowels_entail_wit_2_11 : p051_remove_vowels_entail_wit_2_11.
Axiom proof_of_p051_remove_vowels_return_wit_1 : p051_remove_vowels_return_wit_1.
Axiom proof_of_p051_remove_vowels_partial_solve_wit_1_pure : p051_remove_vowels_partial_solve_wit_1_pure.
Axiom proof_of_p051_remove_vowels_partial_solve_wit_1 : p051_remove_vowels_partial_solve_wit_1.
Axiom proof_of_p051_remove_vowels_partial_solve_wit_2_pure : p051_remove_vowels_partial_solve_wit_2_pure.
Axiom proof_of_p051_remove_vowels_partial_solve_wit_2 : p051_remove_vowels_partial_solve_wit_2.
Axiom proof_of_p051_remove_vowels_partial_solve_wit_3 : p051_remove_vowels_partial_solve_wit_3.
Axiom proof_of_p051_remove_vowels_partial_solve_wit_4 : p051_remove_vowels_partial_solve_wit_4.
Axiom proof_of_p051_remove_vowels_partial_solve_wit_5 : p051_remove_vowels_partial_solve_wit_5.

End VC_Correct.
