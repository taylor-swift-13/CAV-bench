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
Require Import p050_decode_shift.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function encode_shift -----*)

Definition encode_shift_safety_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_50_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition encode_shift_safety_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_50_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition encode_shift_safety_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition encode_shift_safety_wit_4 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 )) ”
) \/
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 )) ”
).

Definition encode_shift_safety_wit_4_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 ) <= INT_MAX) ”
.

Definition encode_shift_safety_wit_4_split_goal_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((INT_MIN) <= (((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 )) ”
.

Definition encode_shift_safety_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) <> (INT_MIN)) \/ (26 <> (-1))) ” 
  &&  “ (26 <> 0) ”
.

Definition encode_shift_safety_wit_6 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 )) ”
) \/
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 )) ”
).

Definition encode_shift_safety_wit_6_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) <= INT_MAX) ”
.

Definition encode_shift_safety_wit_6_split_goal_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 )) ”
.

Definition encode_shift_safety_wit_7 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 )) ”
) \/
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 )) ”
).

Definition encode_shift_safety_wit_7_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) <= INT_MAX) ”
.

Definition encode_shift_safety_wit_7_split_goal_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 )) ”
.

Definition encode_shift_safety_wit_8 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition encode_shift_safety_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition encode_shift_safety_wit_10 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (26 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 26) ”
.

Definition encode_shift_safety_wit_11 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition encode_shift_safety_wit_12 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 )) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition encode_shift_safety_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition encode_shift_entail_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) ((@nil Z)) (0)) = (encode_shift_char ((Znth (k) (l) (0)))))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
).

Definition encode_shift_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) ((@nil Z)) (0)) = (encode_shift_char ((Znth (k) (l) (0)))))) ”
.

Definition encode_shift_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition encode_shift_entail_wit_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  (CharArray.undef_full retval (len + 1 ) )
.

Definition encode_shift_entail_wit_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l_2) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 )) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l_2) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 )) (8))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition encode_shift_entail_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l_2) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 5 ) - 97 ) % ( 26 ) ) + 97 )) (8))) ((@nil Z))))))) = (i + 1 ))
.

Definition encode_shift_return_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((Znth (k_3) (out_l_2) (0)) = (encode_shift_char ((Znth (k_3) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_50_encode_spec l out_l ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_50_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : ((Zlength (out_l_2)) = i)) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((Znth (k_3) (out_l_2) (0)) = (encode_shift_char ((Znth (k_3) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_50_encode_spec l out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition encode_shift_partial_solve_wit_1_pure := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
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
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_50_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition encode_shift_partial_solve_wit_1_pure_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_50_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition encode_shift_partial_solve_wit_1_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition encode_shift_partial_solve_wit_1 := encode_shift_partial_solve_wit_1_pure -> encode_shift_partial_solve_wit_1_aux.

Definition encode_shift_partial_solve_wit_2_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_50_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition encode_shift_partial_solve_wit_2_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_50_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition encode_shift_partial_solve_wit_2 := encode_shift_partial_solve_wit_2_pure -> encode_shift_partial_solve_wit_2_aux.

Definition encode_shift_partial_solve_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition encode_shift_partial_solve_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition encode_shift_partial_solve_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (encode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

(*----- Function p050_decode_shift -----*)

Definition p050_decode_shift_safety_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_50_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p050_decode_shift_safety_wit_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_50_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p050_decode_shift_safety_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p050_decode_shift_safety_wit_4 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) ”
) \/
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) ”
).

Definition p050_decode_shift_safety_wit_4_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 ) <= INT_MAX) ”
.

Definition p050_decode_shift_safety_wit_4_split_goal_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((INT_MIN) <= (((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) ”
.

Definition p050_decode_shift_safety_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) <> (INT_MIN)) \/ (26 <> (-1))) ” 
  &&  “ (26 <> 0) ”
.

Definition p050_decode_shift_safety_wit_6 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 )) ”
) \/
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 )) ”
).

Definition p050_decode_shift_safety_wit_6_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) <= INT_MAX) ”
.

Definition p050_decode_shift_safety_wit_6_split_goal_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 )) ”
.

Definition p050_decode_shift_safety_wit_7 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 )) ”
) \/
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 )) ”
).

Definition p050_decode_shift_safety_wit_7_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) <= INT_MAX) ”
.

Definition p050_decode_shift_safety_wit_7_split_goal_2 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 )) ”
.

Definition p050_decode_shift_safety_wit_8 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (21 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 21) ”
.

Definition p050_decode_shift_safety_wit_9 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p050_decode_shift_safety_wit_10 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (26 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 26) ”
.

Definition p050_decode_shift_safety_wit_11 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p050_decode_shift_safety_wit_12 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p050_decode_shift_safety_wit_13 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p050_decode_shift_entail_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) ((@nil Z)) (0)) = (decode_shift_char ((Znth (k) (l) (0)))))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
).

Definition p050_decode_shift_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) ((@nil Z)) (0)) = (decode_shift_char ((Znth (k) (l) (0)))))) ”
.

Definition p050_decode_shift_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition p050_decode_shift_entail_wit_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_50_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  (CharArray.undef_full retval (len + 1 ) )
.

Definition p050_decode_shift_entail_wit_2 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l_2) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l_2) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) (8))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p050_decode_shift_entail_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l_2) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) (8))) ((@nil Z))))))) = (i + 1 ))
.

Definition p050_decode_shift_return_wit_1 := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l_2)) = i)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((Znth (k_3) (out_l_2) (0)) = (decode_shift_char ((Znth (k_3) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_50_decode_spec l out_l ) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_50_pre l )) (PreH6 : (ascii_range l )) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : ((Zlength (out_l_2)) = i)) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((Znth (k_3) (out_l_2) (0)) = (decode_shift_char ((Znth (k_3) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_50_decode_spec l out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p050_decode_shift_partial_solve_wit_1_pure := 
(
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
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
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_50_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p050_decode_shift_partial_solve_wit_1_pure_split_goal_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_50_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p050_decode_shift_partial_solve_wit_1_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_50_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p050_decode_shift_partial_solve_wit_1 := p050_decode_shift_partial_solve_wit_1_pure -> p050_decode_shift_partial_solve_wit_1_aux.

Definition p050_decode_shift_partial_solve_wit_2_pure := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_50_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p050_decode_shift_partial_solve_wit_2_aux := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_50_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p050_decode_shift_partial_solve_wit_2 := p050_decode_shift_partial_solve_wit_2_pure -> p050_decode_shift_partial_solve_wit_2_aux.

Definition p050_decode_shift_partial_solve_wit_3 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  (((s_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition p050_decode_shift_partial_solve_wit_4 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p050_decode_shift_partial_solve_wit_5 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_50_pre l )) (PreH4 : (ascii_range l )) (PreH5 : (0 <= i)) (PreH6 : (i <= len)) (PreH7 : ((Zlength (out_l)) = i)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0))))))) ,
  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_50_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_l) (0)) = (decode_shift_char ((Znth (k) (l) (0)))))) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_encode_shift_safety_wit_1 : encode_shift_safety_wit_1.
Axiom proof_of_encode_shift_safety_wit_2 : encode_shift_safety_wit_2.
Axiom proof_of_encode_shift_safety_wit_3 : encode_shift_safety_wit_3.
Axiom proof_of_encode_shift_safety_wit_4 : encode_shift_safety_wit_4.
Axiom proof_of_encode_shift_safety_wit_5 : encode_shift_safety_wit_5.
Axiom proof_of_encode_shift_safety_wit_6 : encode_shift_safety_wit_6.
Axiom proof_of_encode_shift_safety_wit_7 : encode_shift_safety_wit_7.
Axiom proof_of_encode_shift_safety_wit_8 : encode_shift_safety_wit_8.
Axiom proof_of_encode_shift_safety_wit_9 : encode_shift_safety_wit_9.
Axiom proof_of_encode_shift_safety_wit_10 : encode_shift_safety_wit_10.
Axiom proof_of_encode_shift_safety_wit_11 : encode_shift_safety_wit_11.
Axiom proof_of_encode_shift_safety_wit_12 : encode_shift_safety_wit_12.
Axiom proof_of_encode_shift_safety_wit_13 : encode_shift_safety_wit_13.
Axiom proof_of_encode_shift_entail_wit_1 : encode_shift_entail_wit_1.
Axiom proof_of_encode_shift_entail_wit_2 : encode_shift_entail_wit_2.
Axiom proof_of_encode_shift_return_wit_1 : encode_shift_return_wit_1.
Axiom proof_of_encode_shift_partial_solve_wit_1_pure : encode_shift_partial_solve_wit_1_pure.
Axiom proof_of_encode_shift_partial_solve_wit_1 : encode_shift_partial_solve_wit_1.
Axiom proof_of_encode_shift_partial_solve_wit_2_pure : encode_shift_partial_solve_wit_2_pure.
Axiom proof_of_encode_shift_partial_solve_wit_2 : encode_shift_partial_solve_wit_2.
Axiom proof_of_encode_shift_partial_solve_wit_3 : encode_shift_partial_solve_wit_3.
Axiom proof_of_encode_shift_partial_solve_wit_4 : encode_shift_partial_solve_wit_4.
Axiom proof_of_encode_shift_partial_solve_wit_5 : encode_shift_partial_solve_wit_5.
Axiom proof_of_p050_decode_shift_safety_wit_1 : p050_decode_shift_safety_wit_1.
Axiom proof_of_p050_decode_shift_safety_wit_2 : p050_decode_shift_safety_wit_2.
Axiom proof_of_p050_decode_shift_safety_wit_3 : p050_decode_shift_safety_wit_3.
Axiom proof_of_p050_decode_shift_safety_wit_4 : p050_decode_shift_safety_wit_4.
Axiom proof_of_p050_decode_shift_safety_wit_5 : p050_decode_shift_safety_wit_5.
Axiom proof_of_p050_decode_shift_safety_wit_6 : p050_decode_shift_safety_wit_6.
Axiom proof_of_p050_decode_shift_safety_wit_7 : p050_decode_shift_safety_wit_7.
Axiom proof_of_p050_decode_shift_safety_wit_8 : p050_decode_shift_safety_wit_8.
Axiom proof_of_p050_decode_shift_safety_wit_9 : p050_decode_shift_safety_wit_9.
Axiom proof_of_p050_decode_shift_safety_wit_10 : p050_decode_shift_safety_wit_10.
Axiom proof_of_p050_decode_shift_safety_wit_11 : p050_decode_shift_safety_wit_11.
Axiom proof_of_p050_decode_shift_safety_wit_12 : p050_decode_shift_safety_wit_12.
Axiom proof_of_p050_decode_shift_safety_wit_13 : p050_decode_shift_safety_wit_13.
Axiom proof_of_p050_decode_shift_entail_wit_1 : p050_decode_shift_entail_wit_1.
Axiom proof_of_p050_decode_shift_entail_wit_2 : p050_decode_shift_entail_wit_2.
Axiom proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Axiom proof_of_p050_decode_shift_partial_solve_wit_1_pure : p050_decode_shift_partial_solve_wit_1_pure.
Axiom proof_of_p050_decode_shift_partial_solve_wit_1 : p050_decode_shift_partial_solve_wit_1.
Axiom proof_of_p050_decode_shift_partial_solve_wit_2_pure : p050_decode_shift_partial_solve_wit_2_pure.
Axiom proof_of_p050_decode_shift_partial_solve_wit_2 : p050_decode_shift_partial_solve_wit_2.
Axiom proof_of_p050_decode_shift_partial_solve_wit_3 : p050_decode_shift_partial_solve_wit_3.
Axiom proof_of_p050_decode_shift_partial_solve_wit_4 : p050_decode_shift_partial_solve_wit_4.
Axiom proof_of_p050_decode_shift_partial_solve_wit_5 : p050_decode_shift_partial_solve_wit_5.

End VC_Correct.
