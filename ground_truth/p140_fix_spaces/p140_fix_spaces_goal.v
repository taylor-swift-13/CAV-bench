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
Require Import p140_fix_spaces.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p140_fix_spaces -----*)

Definition p140_fix_spaces_safety_wit_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_2 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "spacelen" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_140_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (0 <= spacelen)) (PreH11 : ((k + spacelen ) <= i)) (PreH12 : (k = (Zlength (out_l)))) (PreH13 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH14 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH15 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH15 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((spacelen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH15 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH15 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen = 1)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_11 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_12 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen <> 1)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen = 2)) (PreH2 : (spacelen <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 2)) (PreH3 : (spacelen <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 2)) (PreH3 : (spacelen <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_17 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 2)) (PreH3 : (spacelen <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_18 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_19 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_20 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen <> 2)) (PreH2 : (spacelen <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_21 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen > 2)) (PreH2 : (spacelen <> 2)) (PreH3 : (spacelen <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_22 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen > 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_23 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen > 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_24 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_25 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_26 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen > 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_27 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen <= 2)) (PreH2 : (spacelen <> 2)) (PreH3 : (spacelen <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_28 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_29 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_30 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= ((k + 1 ) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH20 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((((k + 1 ) + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((k + 1 ) + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_31 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= ((k + 1 ) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH20 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_32 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH20 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (45) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_33 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH20 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (45) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_34 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_35 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_36 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH15 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_37 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_38 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= ((k + 1 ) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH20 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (((k + 1 ) + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_39 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH20 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (45) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_40 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_41 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_140_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (0 <= spacelen)) (PreH11 : ((k + spacelen ) <= i)) (PreH12 : (k = (Zlength (out_l)))) (PreH13 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH14 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH15 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_42 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH15 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_43 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 1)) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_44 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 1)) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_45 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen <> 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH15 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_46 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen = 2)) (PreH2 : (spacelen <> 1)) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_47 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 2)) (PreH3 : (spacelen <> 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_48 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 2)) (PreH3 : (spacelen <> 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_49 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 2)) (PreH3 : (spacelen <> 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_50 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_51 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_52 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen <> 2)) (PreH2 : (spacelen <> 1)) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_53 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen > 2)) (PreH2 : (spacelen <> 2)) (PreH3 : (spacelen <> 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_54 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen > 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_55 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen > 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_56 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 1)) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_57 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_58 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen > 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_59 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen <= 2)) (PreH2 : (spacelen <> 2)) (PreH3 : (spacelen <> 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_entail_wit_1 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((0 + 0 ) <= 0) ” 
  &&  “ (0 = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < 0)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (0) (l))) ” 
  &&  “ (0 = (fix_spaces_pending (0) (l))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ (0 = (fix_spaces_pending (0) (l))) ” 
  &&  “ ((@nil Z) = (fix_spaces_prefix (0) (l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < 0)) -> ((Znth (j_2) ((@nil Z)) (0)) <> 0)) ” 
  &&  “ (0 = (Zlength ((@nil Z)))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
).

Definition p140_fix_spaces_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ (0 = (fix_spaces_pending (0) (l))) ”
.

Definition p140_fix_spaces_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ ((@nil Z) = (fix_spaces_prefix (0) (l))) ”
.

Definition p140_fix_spaces_entail_wit_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < 0)) -> ((Znth (j_2) ((@nil Z)) (0)) <> 0)) ”
.

Definition p140_fix_spaces_entail_wit_1_split_goal_4 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ (0 = (Zlength ((@nil Z)))) ”
.

Definition p140_fix_spaces_entail_wit_1_split_goal_5 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ”
.

Definition p140_fix_spaces_entail_wit_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  (CharArray.undef_full retval (len + 1 ) )
.

Definition p140_fix_spaces_entail_wit_2_1 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l_2)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH15 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= (i + 1 )) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((k + (spacelen + 1 ) ) <= (i + 1 )) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l_2)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH15 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  TT && emp 
|--
  “ ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ (out_l_2 = (fix_spaces_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p140_fix_spaces_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l_2)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH15 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((spacelen + 1 ) = (fix_spaces_pending ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l_2)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH15 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (k = (Zlength ((fix_spaces_prefix ((i + 1 )) (l)))))
.

Definition p140_fix_spaces_entail_wit_2_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l_2)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH15 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (out_l_2 = (fix_spaces_prefix ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_2 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l_2)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH18 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (((k + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((((k + 1 ) + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < ((k + 1 ) + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) out_l )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l_2)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH18 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  TT && emp 
|--
  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (fix_spaces_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p140_fix_spaces_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l_2)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH18 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (0 = (fix_spaces_pending ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l_2)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH18 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l)))))
.

Definition p140_fix_spaces_entail_wit_2_2_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l_2)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH18 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (fix_spaces_prefix ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_3 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= ((k + 1 ) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (((k + 1 ) + 1 ) + 1 )) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (((((k + 1 ) + 1 ) + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (((k + 1 ) + 1 ) + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (((k + 1 ) + 1 ) + 1 ) out_l )
  **  (CharArray.undef_seg out (((k + 1 ) + 1 ) + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= ((k + 1 ) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  TT && emp 
|--
  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((((k + 1 ) + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((app ((app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (fix_spaces_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p140_fix_spaces_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= ((k + 1 ) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (0 = (fix_spaces_pending ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= ((k + 1 ) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((((k + 1 ) + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l)))))
.

Definition p140_fix_spaces_entail_wit_2_3_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= ((k + 1 ) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((app ((app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (fix_spaces_prefix ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_4 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l_2) ((cons (45) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (((k + 1 ) + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ ((((k + 1 ) + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < ((k + 1 ) + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) out_l )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  TT && emp 
|--
  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((app ((app (out_l_2) ((cons (45) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (fix_spaces_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p140_fix_spaces_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (0 = (fix_spaces_pending ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (((k + 1 ) + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l)))))
.

Definition p140_fix_spaces_entail_wit_2_4_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k)) (PreH15 : (k <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k + spacelen ) <= i)) (PreH18 : (k = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((app ((app (out_l_2) ((cons (45) ((@nil Z)))))) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (fix_spaces_prefix ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_5 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l_2)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH19 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (((k + 1 ) + 0 ) <= (i + 1 )) ” 
  &&  “ ((k + 1 ) = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (k + 1 ))) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix ((i + 1 )) (l))) ” 
  &&  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (k + 1 ) out_l )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l_2)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH19 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  TT && emp 
|--
  “ (0 = (fix_spaces_pending ((i + 1 )) (l))) ” 
  &&  “ ((k + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l))))) ” 
  &&  “ ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (fix_spaces_prefix ((i + 1 )) (l))) ”
  &&  emp
).

Definition p140_fix_spaces_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l_2)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH19 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (0 = (fix_spaces_pending ((i + 1 )) (l)))
.

Definition p140_fix_spaces_entail_wit_2_5_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l_2)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH19 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((k + 1 ) = (Zlength ((fix_spaces_prefix ((i + 1 )) (l)))))
.

Definition p140_fix_spaces_entail_wit_2_5_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l_2)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH19 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) = (fix_spaces_prefix ((i + 1 )) (l)))
.

Definition p140_fix_spaces_return_wit_1 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) (PreH1 : (0 <= (k_3 + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k_3)) (PreH12 : (k_3 <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k_3 + spacelen ) <= i)) (PreH15 : (k_3 = (Zlength (out_l_2)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_3)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH17 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k_3 + 1 ) + 1 ) (app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k_3 + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) (PreH1 : (0 <= ((k_3 + 1 ) + 1 ))) (PreH2 : (0 <= (k_3 + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k_3)) (PreH13 : (k_3 <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k_3 + spacelen ) <= i)) (PreH16 : (k_3 = (Zlength (out_l_2)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_3)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH18 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k_3 + 1 ) + 1 ) (app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k_3 + 1 ) + 1 ) (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((Zlength (out_l)) + 1 ) (len + 1 ) )
).

Definition p140_fix_spaces_return_wit_2 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) (PreH1 : (0 <= ((k_3 + 1 ) + 1 ))) (PreH2 : (0 <= (k_3 + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen = 2)) (PreH5 : (spacelen <> 1)) (PreH6 : (i >= len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k_3)) (PreH14 : (k_3 <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k_3 + spacelen ) <= i)) (PreH17 : (k_3 = (Zlength (out_l_2)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_3)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH19 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (((k_3 + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k_3 + 1 ) + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) (PreH1 : (0 <= (((k_3 + 1 ) + 1 ) + 1 ))) (PreH2 : (0 <= ((k_3 + 1 ) + 1 ))) (PreH3 : (0 <= (k_3 + 1 ))) (PreH4 : (0 <= (len + 1 ))) (PreH5 : (spacelen = 2)) (PreH6 : (spacelen <> 1)) (PreH7 : (i >= len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k_3)) (PreH15 : (k_3 <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k_3 + spacelen ) <= i)) (PreH18 : (k_3 = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_3)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (((k_3 + 1 ) + 1 ) + 1 ) (app ((app ((app (out_l_2) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (((k_3 + 1 ) + 1 ) + 1 ) (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((Zlength (out_l)) + 1 ) (len + 1 ) )
).

Definition p140_fix_spaces_return_wit_3 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) (PreH1 : (0 <= (k_3 + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen > 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : (i >= len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k_3)) (PreH14 : (k_3 <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k_3 + spacelen ) <= i)) (PreH17 : (k_3 = (Zlength (out_l_2)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_3)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH19 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k_3 + 1 ) + 1 ) (app ((app (out_l_2) ((cons (45) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k_3 + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) (PreH1 : (0 <= ((k_3 + 1 ) + 1 ))) (PreH2 : (0 <= (k_3 + 1 ))) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (spacelen > 2)) (PreH5 : (spacelen <> 2)) (PreH6 : (spacelen <> 1)) (PreH7 : (i >= len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_140_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= k_3)) (PreH15 : (k_3 <= i)) (PreH16 : (0 <= spacelen)) (PreH17 : ((k_3 + spacelen ) <= i)) (PreH18 : (k_3 = (Zlength (out_l_2)))) (PreH19 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_3)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH20 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH21 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k_3 + 1 ) + 1 ) (app ((app (out_l_2) ((cons (45) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k_3 + 1 ) + 1 ) (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((Zlength (out_l)) + 1 ) (len + 1 ) )
).

Definition p140_fix_spaces_return_wit_4 := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen <= 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k_3)) (PreH13 : (k_3 <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k_3 + spacelen ) <= i)) (PreH16 : (k_3 = (Zlength (out_l_2)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_3)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH18 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k_3 + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k_3 + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (out_len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < out_len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= len) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (spacelen: Z) (k_3: Z) (i: Z) (PreH1 : (0 <= (k_3 + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen <= 2)) (PreH4 : (spacelen <> 2)) (PreH5 : (spacelen <> 1)) (PreH6 : (i >= len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k_3)) (PreH14 : (k_3 <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k_3 + spacelen ) <= i)) (PreH17 : (k_3 = (Zlength (out_l_2)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_3)) -> ((Znth (j_2) (out_l_2) (0)) <> 0))) (PreH19 : (out_l_2 = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k_3 + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k_3 + 1 ) (len + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (0 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) <= len) ” 
  &&  “ (problem_140_spec l out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((Zlength (out_l)) + 1 ) (len + 1 ) )
).

Definition p140_fix_spaces_partial_solve_wit_1_pure := 
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p140_fix_spaces_partial_solve_wit_1_pure_split_goal_1 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p140_fix_spaces_partial_solve_wit_1_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_1 := p140_fix_spaces_partial_solve_wit_1_pure -> p140_fix_spaces_partial_solve_wit_1_aux.

Definition p140_fix_spaces_partial_solve_wit_2_pure := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p140_fix_spaces_partial_solve_wit_2_aux := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_2 := p140_fix_spaces_partial_solve_wit_2_pure -> p140_fix_spaces_partial_solve_wit_2_aux.

Definition p140_fix_spaces_partial_solve_wit_3 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_140_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : (0 <= k)) (PreH9 : (k <= i)) (PreH10 : (0 <= spacelen)) (PreH11 : ((k + spacelen ) <= i)) (PreH12 : (k = (Zlength (out_l)))) (PreH13 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH14 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH15 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((text_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i text_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_4 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen = 1)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_5 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen = 2)) (PreH2 : (spacelen <> 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_6 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 2)) (PreH3 : (spacelen <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_7 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen > 2)) (PreH2 : (spacelen <> 2)) (PreH3 : (spacelen <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_8 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 1)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_9 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (((k + 1 ) + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out ((k + 1 ) + 1 ) ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_10 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen > 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_140_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= k)) (PreH14 : (k <= i)) (PreH15 : (0 <= spacelen)) (PreH16 : ((k + spacelen ) <= i)) (PreH17 : (k = (Zlength (out_l)))) (PreH18 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH19 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH20 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_11 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen <= 2)) (PreH2 : (spacelen <> 2)) (PreH3 : (spacelen <> 1)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 32) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_12 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen = 1)) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_140_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= k)) (PreH10 : (k <= i)) (PreH11 : (0 <= spacelen)) (PreH12 : ((k + spacelen ) <= i)) (PreH13 : (k = (Zlength (out_l)))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH15 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH16 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_13 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen = 2)) (PreH2 : (spacelen <> 1)) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_14 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 2)) (PreH3 : (spacelen <> 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_15 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen > 2)) (PreH2 : (spacelen <> 2)) (PreH3 : (spacelen <> 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
.

Definition p140_fix_spaces_partial_solve_wit_16 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen = 1)) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_140_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= k)) (PreH11 : (k <= i)) (PreH12 : (0 <= spacelen)) (PreH13 : ((k + spacelen ) <= i)) (PreH14 : (k = (Zlength (out_l)))) (PreH15 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH16 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH17 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app (out_l) ((cons (95) ((@nil Z))))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_17 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (spacelen = 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (((k + 1 ) + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out ((k + 1 ) + 1 ) ((k + 1 ) + 1 ) (len + 1 ) )
  **  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_l) ((cons (95) ((@nil Z)))))) ((cons (95) ((@nil Z))))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_18 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (spacelen > 2)) (PreH3 : (spacelen <> 2)) (PreH4 : (spacelen <> 1)) (PreH5 : (i >= len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_140_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= k)) (PreH13 : (k <= i)) (PreH14 : (0 <= spacelen)) (PreH15 : ((k + spacelen ) <= i)) (PreH16 : (k = (Zlength (out_l)))) (PreH17 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH18 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH19 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (len + 1 ) )
  **  (CharArray.full out (k + 1 ) (app (out_l) ((cons (45) ((@nil Z))))) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p140_fix_spaces_partial_solve_wit_19 := 
forall (text_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (spacelen: Z) (k: Z) (i: Z) (PreH1 : (spacelen <= 2)) (PreH2 : (spacelen <> 2)) (PreH3 : (spacelen <> 1)) (PreH4 : (i >= len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_140_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= k)) (PreH12 : (k <= i)) (PreH13 : (0 <= spacelen)) (PreH14 : ((k + spacelen ) <= i)) (PreH15 : (k = (Zlength (out_l)))) (PreH16 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0))) (PreH17 : (out_l = (fix_spaces_prefix (i) (l)))) (PreH18 : (spacelen = (fix_spaces_pending (i) (l)))) ,
  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_140_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ ((k + spacelen ) <= i) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth (j_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out_l = (fix_spaces_prefix (i) (l))) ” 
  &&  “ (spacelen = (fix_spaces_pending (i) (l))) ”
  &&  (((out + (k * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (len + 1 ) )
  **  (CharArray.full text_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p140_fix_spaces_safety_wit_1 : p140_fix_spaces_safety_wit_1.
Axiom proof_of_p140_fix_spaces_safety_wit_2 : p140_fix_spaces_safety_wit_2.
Axiom proof_of_p140_fix_spaces_safety_wit_3 : p140_fix_spaces_safety_wit_3.
Axiom proof_of_p140_fix_spaces_safety_wit_4 : p140_fix_spaces_safety_wit_4.
Axiom proof_of_p140_fix_spaces_safety_wit_5 : p140_fix_spaces_safety_wit_5.
Axiom proof_of_p140_fix_spaces_safety_wit_6 : p140_fix_spaces_safety_wit_6.
Axiom proof_of_p140_fix_spaces_safety_wit_7 : p140_fix_spaces_safety_wit_7.
Axiom proof_of_p140_fix_spaces_safety_wit_8 : p140_fix_spaces_safety_wit_8.
Axiom proof_of_p140_fix_spaces_safety_wit_9 : p140_fix_spaces_safety_wit_9.
Axiom proof_of_p140_fix_spaces_safety_wit_10 : p140_fix_spaces_safety_wit_10.
Axiom proof_of_p140_fix_spaces_safety_wit_11 : p140_fix_spaces_safety_wit_11.
Axiom proof_of_p140_fix_spaces_safety_wit_12 : p140_fix_spaces_safety_wit_12.
Axiom proof_of_p140_fix_spaces_safety_wit_13 : p140_fix_spaces_safety_wit_13.
Axiom proof_of_p140_fix_spaces_safety_wit_14 : p140_fix_spaces_safety_wit_14.
Axiom proof_of_p140_fix_spaces_safety_wit_15 : p140_fix_spaces_safety_wit_15.
Axiom proof_of_p140_fix_spaces_safety_wit_16 : p140_fix_spaces_safety_wit_16.
Axiom proof_of_p140_fix_spaces_safety_wit_17 : p140_fix_spaces_safety_wit_17.
Axiom proof_of_p140_fix_spaces_safety_wit_18 : p140_fix_spaces_safety_wit_18.
Axiom proof_of_p140_fix_spaces_safety_wit_19 : p140_fix_spaces_safety_wit_19.
Axiom proof_of_p140_fix_spaces_safety_wit_20 : p140_fix_spaces_safety_wit_20.
Axiom proof_of_p140_fix_spaces_safety_wit_21 : p140_fix_spaces_safety_wit_21.
Axiom proof_of_p140_fix_spaces_safety_wit_22 : p140_fix_spaces_safety_wit_22.
Axiom proof_of_p140_fix_spaces_safety_wit_23 : p140_fix_spaces_safety_wit_23.
Axiom proof_of_p140_fix_spaces_safety_wit_24 : p140_fix_spaces_safety_wit_24.
Axiom proof_of_p140_fix_spaces_safety_wit_25 : p140_fix_spaces_safety_wit_25.
Axiom proof_of_p140_fix_spaces_safety_wit_26 : p140_fix_spaces_safety_wit_26.
Axiom proof_of_p140_fix_spaces_safety_wit_27 : p140_fix_spaces_safety_wit_27.
Axiom proof_of_p140_fix_spaces_safety_wit_28 : p140_fix_spaces_safety_wit_28.
Axiom proof_of_p140_fix_spaces_safety_wit_29 : p140_fix_spaces_safety_wit_29.
Axiom proof_of_p140_fix_spaces_safety_wit_30 : p140_fix_spaces_safety_wit_30.
Axiom proof_of_p140_fix_spaces_safety_wit_31 : p140_fix_spaces_safety_wit_31.
Axiom proof_of_p140_fix_spaces_safety_wit_32 : p140_fix_spaces_safety_wit_32.
Axiom proof_of_p140_fix_spaces_safety_wit_33 : p140_fix_spaces_safety_wit_33.
Axiom proof_of_p140_fix_spaces_safety_wit_34 : p140_fix_spaces_safety_wit_34.
Axiom proof_of_p140_fix_spaces_safety_wit_35 : p140_fix_spaces_safety_wit_35.
Axiom proof_of_p140_fix_spaces_safety_wit_36 : p140_fix_spaces_safety_wit_36.
Axiom proof_of_p140_fix_spaces_safety_wit_37 : p140_fix_spaces_safety_wit_37.
Axiom proof_of_p140_fix_spaces_safety_wit_38 : p140_fix_spaces_safety_wit_38.
Axiom proof_of_p140_fix_spaces_safety_wit_39 : p140_fix_spaces_safety_wit_39.
Axiom proof_of_p140_fix_spaces_safety_wit_40 : p140_fix_spaces_safety_wit_40.
Axiom proof_of_p140_fix_spaces_safety_wit_41 : p140_fix_spaces_safety_wit_41.
Axiom proof_of_p140_fix_spaces_safety_wit_42 : p140_fix_spaces_safety_wit_42.
Axiom proof_of_p140_fix_spaces_safety_wit_43 : p140_fix_spaces_safety_wit_43.
Axiom proof_of_p140_fix_spaces_safety_wit_44 : p140_fix_spaces_safety_wit_44.
Axiom proof_of_p140_fix_spaces_safety_wit_45 : p140_fix_spaces_safety_wit_45.
Axiom proof_of_p140_fix_spaces_safety_wit_46 : p140_fix_spaces_safety_wit_46.
Axiom proof_of_p140_fix_spaces_safety_wit_47 : p140_fix_spaces_safety_wit_47.
Axiom proof_of_p140_fix_spaces_safety_wit_48 : p140_fix_spaces_safety_wit_48.
Axiom proof_of_p140_fix_spaces_safety_wit_49 : p140_fix_spaces_safety_wit_49.
Axiom proof_of_p140_fix_spaces_safety_wit_50 : p140_fix_spaces_safety_wit_50.
Axiom proof_of_p140_fix_spaces_safety_wit_51 : p140_fix_spaces_safety_wit_51.
Axiom proof_of_p140_fix_spaces_safety_wit_52 : p140_fix_spaces_safety_wit_52.
Axiom proof_of_p140_fix_spaces_safety_wit_53 : p140_fix_spaces_safety_wit_53.
Axiom proof_of_p140_fix_spaces_safety_wit_54 : p140_fix_spaces_safety_wit_54.
Axiom proof_of_p140_fix_spaces_safety_wit_55 : p140_fix_spaces_safety_wit_55.
Axiom proof_of_p140_fix_spaces_safety_wit_56 : p140_fix_spaces_safety_wit_56.
Axiom proof_of_p140_fix_spaces_safety_wit_57 : p140_fix_spaces_safety_wit_57.
Axiom proof_of_p140_fix_spaces_safety_wit_58 : p140_fix_spaces_safety_wit_58.
Axiom proof_of_p140_fix_spaces_safety_wit_59 : p140_fix_spaces_safety_wit_59.
Axiom proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2_1 : p140_fix_spaces_entail_wit_2_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2_2 : p140_fix_spaces_entail_wit_2_2.
Axiom proof_of_p140_fix_spaces_entail_wit_2_3 : p140_fix_spaces_entail_wit_2_3.
Axiom proof_of_p140_fix_spaces_entail_wit_2_4 : p140_fix_spaces_entail_wit_2_4.
Axiom proof_of_p140_fix_spaces_entail_wit_2_5 : p140_fix_spaces_entail_wit_2_5.
Axiom proof_of_p140_fix_spaces_return_wit_1 : p140_fix_spaces_return_wit_1.
Axiom proof_of_p140_fix_spaces_return_wit_2 : p140_fix_spaces_return_wit_2.
Axiom proof_of_p140_fix_spaces_return_wit_3 : p140_fix_spaces_return_wit_3.
Axiom proof_of_p140_fix_spaces_return_wit_4 : p140_fix_spaces_return_wit_4.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_1_pure : p140_fix_spaces_partial_solve_wit_1_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_1 : p140_fix_spaces_partial_solve_wit_1.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_2_pure : p140_fix_spaces_partial_solve_wit_2_pure.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_2 : p140_fix_spaces_partial_solve_wit_2.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_3 : p140_fix_spaces_partial_solve_wit_3.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_4 : p140_fix_spaces_partial_solve_wit_4.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_5 : p140_fix_spaces_partial_solve_wit_5.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_6 : p140_fix_spaces_partial_solve_wit_6.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_7 : p140_fix_spaces_partial_solve_wit_7.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_8 : p140_fix_spaces_partial_solve_wit_8.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_9 : p140_fix_spaces_partial_solve_wit_9.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_10 : p140_fix_spaces_partial_solve_wit_10.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_11 : p140_fix_spaces_partial_solve_wit_11.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_12 : p140_fix_spaces_partial_solve_wit_12.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_13 : p140_fix_spaces_partial_solve_wit_13.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_14 : p140_fix_spaces_partial_solve_wit_14.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_15 : p140_fix_spaces_partial_solve_wit_15.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_16 : p140_fix_spaces_partial_solve_wit_16.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_17 : p140_fix_spaces_partial_solve_wit_17.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_18 : p140_fix_spaces_partial_solve_wit_18.
Axiom proof_of_p140_fix_spaces_partial_solve_wit_19 : p140_fix_spaces_partial_solve_wit_19.

End VC_Correct.
