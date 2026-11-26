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
Require Import p093_encode.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p093_encode -----*)

Definition p093_encode_safety_wit_1 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p093_encode_safety_wit_2 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p093_encode_safety_wit_3 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p093_encode_safety_wit_4 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_93_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_5 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_93_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : ((Zlength (out_l)) = i)) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p093_encode_safety_wit_6 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ”
.

Definition p093_encode_safety_wit_7 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p093_encode_safety_wit_8 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : (i < len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_93_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : ((Zlength (out_l)) = i)) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_9 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_10 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_11 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p093_encode_safety_wit_12 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p093_encode_safety_wit_13 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_14 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ”
.

Definition p093_encode_safety_wit_15 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p093_encode_safety_wit_16 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_17 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_18 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH3 : (i < len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l)) = i)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_19 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_20 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_21 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_22 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_23 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_24 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_25 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_26 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_27 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_28 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_29 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_30 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_31 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_32 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_33 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_34 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_35 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_36 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_37 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_38 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_39 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_40 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_41 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_42 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_43 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_44 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_45 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_46 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_47 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_48 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_49 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_50 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_51 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_52 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_53 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_54 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_55 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_56 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_57 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_58 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_59 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_60 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_61 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_62 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_63 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_64 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_65 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_66 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_67 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_68 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_69 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_70 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_71 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_72 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_73 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_74 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_75 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_76 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_77 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_78 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_79 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_80 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_81 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_82 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_83 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_84 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_85 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_86 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_87 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_88 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_89 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_90 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_91 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_92 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_93 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_94 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_95 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_96 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 111)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_97 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 111)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_98 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 111)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_99 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 111)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_100 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 101)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_101 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 101)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_102 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 101)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_103 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 101)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_104 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 85)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_105 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 85)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_106 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 85)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_107 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 85)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_108 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 73)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_109 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 73)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_110 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 73)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_111 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 73)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_112 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_113 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_114 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_115 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_116 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 69)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_117 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 69)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_118 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 69)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_119 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 69)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_120 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 79)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_121 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 79)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_122 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 79)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_123 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 79)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_124 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 97)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_125 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 97)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_126 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 97)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_127 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 97)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_128 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 105)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_129 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 105)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_130 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 105)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_131 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 105)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_132 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 117)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_133 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 117)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_134 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 117)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_135 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 117)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ))
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_136 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_137 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_138 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_139 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_140 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_141 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_142 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_143 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_144 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_145 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_146 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_147 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_148 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_149 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_150 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_151 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_152 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_153 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_154 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_155 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_156 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_157 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_158 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_159 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_160 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH15 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH16 : (i < len)) (PreH17 : ((Zlength (l)) = len)) (PreH18 : (problem_93_pre l )) (PreH19 : (ascii_range l )) (PreH20 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= len)) (PreH23 : ((Zlength (out_l)) = i)) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_161 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_93_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p093_encode_entail_wit_1 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (out_l)) = 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) ((@nil Z)) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (len + 1 ) )
).

Definition p093_encode_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((Znth (k_2) ((@nil Z)) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
.

Definition p093_encode_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition p093_encode_entail_wit_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p093_encode_entail_wit_1_split_goal_spatial := 
forall (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (retval_2 = len)) (PreH4 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0))) ,
  (CharArray.undef_full retval (retval_2 + 1 ) )
|--
  (CharArray.undef_full retval (len + 1 ) )
.

Definition p093_encode_entail_wit_2_1 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((111 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((111 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_2 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l_2)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l_2)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((111 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l_2)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((111 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_3 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((101 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((101 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_4 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l_2)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l_2)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((101 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l_2)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((101 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_5 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l_2)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l_2)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((85 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l_2)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((85 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_6 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l_2)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l_2)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((85 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l_2)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((85 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_7 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((73 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((73 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_8 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((73 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_8_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((73 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_9 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((65 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_9_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((65 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_10 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l_2)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l_2)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((65 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_10_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l_2)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((65 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_11 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((69 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_11_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l_2)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((69 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_12 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((69 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_12_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l_2)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((69 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_13 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((79 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_13_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l_2)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((79 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_14 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l_2)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l_2)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((79 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_14_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l_2)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((79 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_15 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l_2)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l_2)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((97 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_15_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l_2)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((97 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_16 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l_2)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l_2)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((97 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_16_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l_2)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((97 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_17 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((105 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_17_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l_2)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((105 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_18 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l_2)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l_2)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((105 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_18_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l_2)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((105 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_19 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((117 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_19_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((117 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_20 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) + 2 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((117 + 2 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_20_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((117 + 2 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_21 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_21_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_22 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_22_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 117)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH11 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 )) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_23 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_23_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l_2)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_24 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_24_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l_2)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_entail_wit_2_25 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH15 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH16 : (i < len)) (PreH17 : ((Zlength (l)) = len)) (PreH18 : (problem_93_pre l )) (PreH19 : (ascii_range l )) (PreH20 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= len)) (PreH23 : ((Zlength (out_l_2)) = i)) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (out_l)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (i + 1 ) out_l )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
) \/
(
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH15 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH16 : (i < len)) (PreH17 : ((Zlength (l)) = len)) (PreH18 : (problem_93_pre l )) (PreH19 : (ascii_range l )) (PreH20 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= len)) (PreH23 : ((Zlength (out_l_2)) = i)) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  TT && emp 
|--
  “ ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition p093_encode_entail_wit_2_25_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH15 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH16 : (i < len)) (PreH17 : ((Zlength (l)) = len)) (PreH18 : (problem_93_pre l )) (PreH19 : (ascii_range l )) (PreH20 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH21 : (0 <= i)) (PreH22 : (i <= len)) (PreH23 : ((Zlength (out_l_2)) = i)) (PreH24 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l_2) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  ((Zlength ((app (out_l_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0)) (8))) ((@nil Z))))))) = (i + 1 ))
.

Definition p093_encode_return_wit_1 := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (i >= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_93_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : ((Zlength (out_l_2)) = i)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < i)) -> ((Znth (k_4) (out_l_2) (0)) = (encode_char ((Znth (k_4) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_93_spec l out_l ) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (out_l_2: (@list Z)) (i: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : (0 <= (len + 1 ))) (PreH3 : (i >= len)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : ((Zlength (out_l_2)) = i)) (PreH11 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < i)) -> ((Znth (k_4) (out_l_2) (0)) = (encode_char ((Znth (k_4) (l) (0))))))) ,
  (CharArray.full out (i + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_93_spec l out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p093_encode_partial_solve_wit_1_pure := 
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_93_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (message_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p093_encode_partial_solve_wit_1_pure_split_goal_1 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_93_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p093_encode_partial_solve_wit_1_aux := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_93_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p093_encode_partial_solve_wit_1 := p093_encode_partial_solve_wit_1_pure -> p093_encode_partial_solve_wit_1_aux.

Definition p093_encode_partial_solve_wit_2_pure := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p093_encode_partial_solve_wit_2_aux := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p093_encode_partial_solve_wit_2 := p093_encode_partial_solve_wit_2_pure -> p093_encode_partial_solve_wit_2_aux.

Definition p093_encode_partial_solve_wit_3 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i < len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_93_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((message_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i message_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition p093_encode_partial_solve_wit_4 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 111)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_5 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 111)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_6 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 101)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_7 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 101)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_8 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 85)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_9 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 85)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_10 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 73)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_11 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 73)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_12 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_13 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 65)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : (i < len)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_93_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : ((Zlength (out_l)) = i)) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_14 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 69)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH5 : (i < len)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_93_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : ((Zlength (out_l)) = i)) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_15 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 69)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH6 : (i < len)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_93_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : ((Zlength (out_l)) = i)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_16 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 79)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH7 : (i < len)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_93_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : ((Zlength (out_l)) = i)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_17 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 79)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH8 : (i < len)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_93_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : ((Zlength (out_l)) = i)) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_18 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 97)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH9 : (i < len)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_93_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : ((Zlength (out_l)) = i)) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_19 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 97)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH10 : (i < len)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (problem_93_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= len)) (PreH17 : ((Zlength (out_l)) = i)) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_20 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 105)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH11 : (i < len)) (PreH12 : ((Zlength (l)) = len)) (PreH13 : (problem_93_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= len)) (PreH18 : ((Zlength (out_l)) = i)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_21 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 105)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH12 : (i < len)) (PreH13 : ((Zlength (l)) = len)) (PreH14 : (problem_93_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= len)) (PreH19 : ((Zlength (out_l)) = i)) (PreH20 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_22 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 117)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_23 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 117)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_24 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 117)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_25 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 117)) (PreH2 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111)) (PreH3 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105)) (PreH4 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101)) (PreH5 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97)) (PreH6 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85)) (PreH7 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79)) (PreH8 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73)) (PreH9 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69)) (PreH10 : (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_26 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH13 : (i < len)) (PreH14 : ((Zlength (l)) = len)) (PreH15 : (problem_93_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= len)) (PreH20 : ((Zlength (out_l)) = i)) (PreH21 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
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
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_27 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH14 : (i < len)) (PreH15 : ((Zlength (l)) = len)) (PreH16 : (problem_93_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= len)) (PreH21 : ((Zlength (out_l)) = i)) (PreH22 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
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
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_28 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 117)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 111)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 105)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 101)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 97)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 85)) (PreH7 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 79)) (PreH8 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 73)) (PreH9 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 69)) (PreH10 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 65)) (PreH11 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH12 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH13 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH14 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH15 : (i < len)) (PreH16 : ((Zlength (l)) = len)) (PreH17 : (problem_93_pre l )) (PreH18 : (ascii_range l )) (PreH19 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH20 : (0 <= i)) (PreH21 : (i <= len)) (PreH22 : ((Zlength (out_l)) = i)) (PreH23 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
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
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Definition p093_encode_partial_solve_wit_29 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (out_l: (@list Z)) (i: Z) (PreH1 : (i >= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_93_pre l )) (PreH4 : (ascii_range l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= i)) (PreH7 : (i <= len)) (PreH8 : ((Zlength (out_l)) = i)) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0))))))) ,
  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (out_l)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((Znth (k_2) (out_l) (0)) = (encode_char ((Znth (k_2) (l) (0)))))) ”
  &&  (((out + (len * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full out i out_l )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p093_encode_safety_wit_1 : p093_encode_safety_wit_1.
Axiom proof_of_p093_encode_safety_wit_2 : p093_encode_safety_wit_2.
Axiom proof_of_p093_encode_safety_wit_3 : p093_encode_safety_wit_3.
Axiom proof_of_p093_encode_safety_wit_4 : p093_encode_safety_wit_4.
Axiom proof_of_p093_encode_safety_wit_5 : p093_encode_safety_wit_5.
Axiom proof_of_p093_encode_safety_wit_6 : p093_encode_safety_wit_6.
Axiom proof_of_p093_encode_safety_wit_7 : p093_encode_safety_wit_7.
Axiom proof_of_p093_encode_safety_wit_8 : p093_encode_safety_wit_8.
Axiom proof_of_p093_encode_safety_wit_9 : p093_encode_safety_wit_9.
Axiom proof_of_p093_encode_safety_wit_10 : p093_encode_safety_wit_10.
Axiom proof_of_p093_encode_safety_wit_11 : p093_encode_safety_wit_11.
Axiom proof_of_p093_encode_safety_wit_12 : p093_encode_safety_wit_12.
Axiom proof_of_p093_encode_safety_wit_13 : p093_encode_safety_wit_13.
Axiom proof_of_p093_encode_safety_wit_14 : p093_encode_safety_wit_14.
Axiom proof_of_p093_encode_safety_wit_15 : p093_encode_safety_wit_15.
Axiom proof_of_p093_encode_safety_wit_16 : p093_encode_safety_wit_16.
Axiom proof_of_p093_encode_safety_wit_17 : p093_encode_safety_wit_17.
Axiom proof_of_p093_encode_safety_wit_18 : p093_encode_safety_wit_18.
Axiom proof_of_p093_encode_safety_wit_19 : p093_encode_safety_wit_19.
Axiom proof_of_p093_encode_safety_wit_20 : p093_encode_safety_wit_20.
Axiom proof_of_p093_encode_safety_wit_21 : p093_encode_safety_wit_21.
Axiom proof_of_p093_encode_safety_wit_22 : p093_encode_safety_wit_22.
Axiom proof_of_p093_encode_safety_wit_23 : p093_encode_safety_wit_23.
Axiom proof_of_p093_encode_safety_wit_24 : p093_encode_safety_wit_24.
Axiom proof_of_p093_encode_safety_wit_25 : p093_encode_safety_wit_25.
Axiom proof_of_p093_encode_safety_wit_26 : p093_encode_safety_wit_26.
Axiom proof_of_p093_encode_safety_wit_27 : p093_encode_safety_wit_27.
Axiom proof_of_p093_encode_safety_wit_28 : p093_encode_safety_wit_28.
Axiom proof_of_p093_encode_safety_wit_29 : p093_encode_safety_wit_29.
Axiom proof_of_p093_encode_safety_wit_30 : p093_encode_safety_wit_30.
Axiom proof_of_p093_encode_safety_wit_31 : p093_encode_safety_wit_31.
Axiom proof_of_p093_encode_safety_wit_32 : p093_encode_safety_wit_32.
Axiom proof_of_p093_encode_safety_wit_33 : p093_encode_safety_wit_33.
Axiom proof_of_p093_encode_safety_wit_34 : p093_encode_safety_wit_34.
Axiom proof_of_p093_encode_safety_wit_35 : p093_encode_safety_wit_35.
Axiom proof_of_p093_encode_safety_wit_36 : p093_encode_safety_wit_36.
Axiom proof_of_p093_encode_safety_wit_37 : p093_encode_safety_wit_37.
Axiom proof_of_p093_encode_safety_wit_38 : p093_encode_safety_wit_38.
Axiom proof_of_p093_encode_safety_wit_39 : p093_encode_safety_wit_39.
Axiom proof_of_p093_encode_safety_wit_40 : p093_encode_safety_wit_40.
Axiom proof_of_p093_encode_safety_wit_41 : p093_encode_safety_wit_41.
Axiom proof_of_p093_encode_safety_wit_42 : p093_encode_safety_wit_42.
Axiom proof_of_p093_encode_safety_wit_43 : p093_encode_safety_wit_43.
Axiom proof_of_p093_encode_safety_wit_44 : p093_encode_safety_wit_44.
Axiom proof_of_p093_encode_safety_wit_45 : p093_encode_safety_wit_45.
Axiom proof_of_p093_encode_safety_wit_46 : p093_encode_safety_wit_46.
Axiom proof_of_p093_encode_safety_wit_47 : p093_encode_safety_wit_47.
Axiom proof_of_p093_encode_safety_wit_48 : p093_encode_safety_wit_48.
Axiom proof_of_p093_encode_safety_wit_49 : p093_encode_safety_wit_49.
Axiom proof_of_p093_encode_safety_wit_50 : p093_encode_safety_wit_50.
Axiom proof_of_p093_encode_safety_wit_51 : p093_encode_safety_wit_51.
Axiom proof_of_p093_encode_safety_wit_52 : p093_encode_safety_wit_52.
Axiom proof_of_p093_encode_safety_wit_53 : p093_encode_safety_wit_53.
Axiom proof_of_p093_encode_safety_wit_54 : p093_encode_safety_wit_54.
Axiom proof_of_p093_encode_safety_wit_55 : p093_encode_safety_wit_55.
Axiom proof_of_p093_encode_safety_wit_56 : p093_encode_safety_wit_56.
Axiom proof_of_p093_encode_safety_wit_57 : p093_encode_safety_wit_57.
Axiom proof_of_p093_encode_safety_wit_58 : p093_encode_safety_wit_58.
Axiom proof_of_p093_encode_safety_wit_59 : p093_encode_safety_wit_59.
Axiom proof_of_p093_encode_safety_wit_60 : p093_encode_safety_wit_60.
Axiom proof_of_p093_encode_safety_wit_61 : p093_encode_safety_wit_61.
Axiom proof_of_p093_encode_safety_wit_62 : p093_encode_safety_wit_62.
Axiom proof_of_p093_encode_safety_wit_63 : p093_encode_safety_wit_63.
Axiom proof_of_p093_encode_safety_wit_64 : p093_encode_safety_wit_64.
Axiom proof_of_p093_encode_safety_wit_65 : p093_encode_safety_wit_65.
Axiom proof_of_p093_encode_safety_wit_66 : p093_encode_safety_wit_66.
Axiom proof_of_p093_encode_safety_wit_67 : p093_encode_safety_wit_67.
Axiom proof_of_p093_encode_safety_wit_68 : p093_encode_safety_wit_68.
Axiom proof_of_p093_encode_safety_wit_69 : p093_encode_safety_wit_69.
Axiom proof_of_p093_encode_safety_wit_70 : p093_encode_safety_wit_70.
Axiom proof_of_p093_encode_safety_wit_71 : p093_encode_safety_wit_71.
Axiom proof_of_p093_encode_safety_wit_72 : p093_encode_safety_wit_72.
Axiom proof_of_p093_encode_safety_wit_73 : p093_encode_safety_wit_73.
Axiom proof_of_p093_encode_safety_wit_74 : p093_encode_safety_wit_74.
Axiom proof_of_p093_encode_safety_wit_75 : p093_encode_safety_wit_75.
Axiom proof_of_p093_encode_safety_wit_76 : p093_encode_safety_wit_76.
Axiom proof_of_p093_encode_safety_wit_77 : p093_encode_safety_wit_77.
Axiom proof_of_p093_encode_safety_wit_78 : p093_encode_safety_wit_78.
Axiom proof_of_p093_encode_safety_wit_79 : p093_encode_safety_wit_79.
Axiom proof_of_p093_encode_safety_wit_80 : p093_encode_safety_wit_80.
Axiom proof_of_p093_encode_safety_wit_81 : p093_encode_safety_wit_81.
Axiom proof_of_p093_encode_safety_wit_82 : p093_encode_safety_wit_82.
Axiom proof_of_p093_encode_safety_wit_83 : p093_encode_safety_wit_83.
Axiom proof_of_p093_encode_safety_wit_84 : p093_encode_safety_wit_84.
Axiom proof_of_p093_encode_safety_wit_85 : p093_encode_safety_wit_85.
Axiom proof_of_p093_encode_safety_wit_86 : p093_encode_safety_wit_86.
Axiom proof_of_p093_encode_safety_wit_87 : p093_encode_safety_wit_87.
Axiom proof_of_p093_encode_safety_wit_88 : p093_encode_safety_wit_88.
Axiom proof_of_p093_encode_safety_wit_89 : p093_encode_safety_wit_89.
Axiom proof_of_p093_encode_safety_wit_90 : p093_encode_safety_wit_90.
Axiom proof_of_p093_encode_safety_wit_91 : p093_encode_safety_wit_91.
Axiom proof_of_p093_encode_safety_wit_92 : p093_encode_safety_wit_92.
Axiom proof_of_p093_encode_safety_wit_93 : p093_encode_safety_wit_93.
Axiom proof_of_p093_encode_safety_wit_94 : p093_encode_safety_wit_94.
Axiom proof_of_p093_encode_safety_wit_95 : p093_encode_safety_wit_95.
Axiom proof_of_p093_encode_safety_wit_96 : p093_encode_safety_wit_96.
Axiom proof_of_p093_encode_safety_wit_97 : p093_encode_safety_wit_97.
Axiom proof_of_p093_encode_safety_wit_98 : p093_encode_safety_wit_98.
Axiom proof_of_p093_encode_safety_wit_99 : p093_encode_safety_wit_99.
Axiom proof_of_p093_encode_safety_wit_100 : p093_encode_safety_wit_100.
Axiom proof_of_p093_encode_safety_wit_101 : p093_encode_safety_wit_101.
Axiom proof_of_p093_encode_safety_wit_102 : p093_encode_safety_wit_102.
Axiom proof_of_p093_encode_safety_wit_103 : p093_encode_safety_wit_103.
Axiom proof_of_p093_encode_safety_wit_104 : p093_encode_safety_wit_104.
Axiom proof_of_p093_encode_safety_wit_105 : p093_encode_safety_wit_105.
Axiom proof_of_p093_encode_safety_wit_106 : p093_encode_safety_wit_106.
Axiom proof_of_p093_encode_safety_wit_107 : p093_encode_safety_wit_107.
Axiom proof_of_p093_encode_safety_wit_108 : p093_encode_safety_wit_108.
Axiom proof_of_p093_encode_safety_wit_109 : p093_encode_safety_wit_109.
Axiom proof_of_p093_encode_safety_wit_110 : p093_encode_safety_wit_110.
Axiom proof_of_p093_encode_safety_wit_111 : p093_encode_safety_wit_111.
Axiom proof_of_p093_encode_safety_wit_112 : p093_encode_safety_wit_112.
Axiom proof_of_p093_encode_safety_wit_113 : p093_encode_safety_wit_113.
Axiom proof_of_p093_encode_safety_wit_114 : p093_encode_safety_wit_114.
Axiom proof_of_p093_encode_safety_wit_115 : p093_encode_safety_wit_115.
Axiom proof_of_p093_encode_safety_wit_116 : p093_encode_safety_wit_116.
Axiom proof_of_p093_encode_safety_wit_117 : p093_encode_safety_wit_117.
Axiom proof_of_p093_encode_safety_wit_118 : p093_encode_safety_wit_118.
Axiom proof_of_p093_encode_safety_wit_119 : p093_encode_safety_wit_119.
Axiom proof_of_p093_encode_safety_wit_120 : p093_encode_safety_wit_120.
Axiom proof_of_p093_encode_safety_wit_121 : p093_encode_safety_wit_121.
Axiom proof_of_p093_encode_safety_wit_122 : p093_encode_safety_wit_122.
Axiom proof_of_p093_encode_safety_wit_123 : p093_encode_safety_wit_123.
Axiom proof_of_p093_encode_safety_wit_124 : p093_encode_safety_wit_124.
Axiom proof_of_p093_encode_safety_wit_125 : p093_encode_safety_wit_125.
Axiom proof_of_p093_encode_safety_wit_126 : p093_encode_safety_wit_126.
Axiom proof_of_p093_encode_safety_wit_127 : p093_encode_safety_wit_127.
Axiom proof_of_p093_encode_safety_wit_128 : p093_encode_safety_wit_128.
Axiom proof_of_p093_encode_safety_wit_129 : p093_encode_safety_wit_129.
Axiom proof_of_p093_encode_safety_wit_130 : p093_encode_safety_wit_130.
Axiom proof_of_p093_encode_safety_wit_131 : p093_encode_safety_wit_131.
Axiom proof_of_p093_encode_safety_wit_132 : p093_encode_safety_wit_132.
Axiom proof_of_p093_encode_safety_wit_133 : p093_encode_safety_wit_133.
Axiom proof_of_p093_encode_safety_wit_134 : p093_encode_safety_wit_134.
Axiom proof_of_p093_encode_safety_wit_135 : p093_encode_safety_wit_135.
Axiom proof_of_p093_encode_safety_wit_136 : p093_encode_safety_wit_136.
Axiom proof_of_p093_encode_safety_wit_137 : p093_encode_safety_wit_137.
Axiom proof_of_p093_encode_safety_wit_138 : p093_encode_safety_wit_138.
Axiom proof_of_p093_encode_safety_wit_139 : p093_encode_safety_wit_139.
Axiom proof_of_p093_encode_safety_wit_140 : p093_encode_safety_wit_140.
Axiom proof_of_p093_encode_safety_wit_141 : p093_encode_safety_wit_141.
Axiom proof_of_p093_encode_safety_wit_142 : p093_encode_safety_wit_142.
Axiom proof_of_p093_encode_safety_wit_143 : p093_encode_safety_wit_143.
Axiom proof_of_p093_encode_safety_wit_144 : p093_encode_safety_wit_144.
Axiom proof_of_p093_encode_safety_wit_145 : p093_encode_safety_wit_145.
Axiom proof_of_p093_encode_safety_wit_146 : p093_encode_safety_wit_146.
Axiom proof_of_p093_encode_safety_wit_147 : p093_encode_safety_wit_147.
Axiom proof_of_p093_encode_safety_wit_148 : p093_encode_safety_wit_148.
Axiom proof_of_p093_encode_safety_wit_149 : p093_encode_safety_wit_149.
Axiom proof_of_p093_encode_safety_wit_150 : p093_encode_safety_wit_150.
Axiom proof_of_p093_encode_safety_wit_151 : p093_encode_safety_wit_151.
Axiom proof_of_p093_encode_safety_wit_152 : p093_encode_safety_wit_152.
Axiom proof_of_p093_encode_safety_wit_153 : p093_encode_safety_wit_153.
Axiom proof_of_p093_encode_safety_wit_154 : p093_encode_safety_wit_154.
Axiom proof_of_p093_encode_safety_wit_155 : p093_encode_safety_wit_155.
Axiom proof_of_p093_encode_safety_wit_156 : p093_encode_safety_wit_156.
Axiom proof_of_p093_encode_safety_wit_157 : p093_encode_safety_wit_157.
Axiom proof_of_p093_encode_safety_wit_158 : p093_encode_safety_wit_158.
Axiom proof_of_p093_encode_safety_wit_159 : p093_encode_safety_wit_159.
Axiom proof_of_p093_encode_safety_wit_160 : p093_encode_safety_wit_160.
Axiom proof_of_p093_encode_safety_wit_161 : p093_encode_safety_wit_161.
Axiom proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Axiom proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Axiom proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Axiom proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Axiom proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Axiom proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Axiom proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Axiom proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Axiom proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Axiom proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Axiom proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Axiom proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Axiom proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Axiom proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Axiom proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Axiom proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Axiom proof_of_p093_encode_entail_wit_2_16 : p093_encode_entail_wit_2_16.
Axiom proof_of_p093_encode_entail_wit_2_17 : p093_encode_entail_wit_2_17.
Axiom proof_of_p093_encode_entail_wit_2_18 : p093_encode_entail_wit_2_18.
Axiom proof_of_p093_encode_entail_wit_2_19 : p093_encode_entail_wit_2_19.
Axiom proof_of_p093_encode_entail_wit_2_20 : p093_encode_entail_wit_2_20.
Axiom proof_of_p093_encode_entail_wit_2_21 : p093_encode_entail_wit_2_21.
Axiom proof_of_p093_encode_entail_wit_2_22 : p093_encode_entail_wit_2_22.
Axiom proof_of_p093_encode_entail_wit_2_23 : p093_encode_entail_wit_2_23.
Axiom proof_of_p093_encode_entail_wit_2_24 : p093_encode_entail_wit_2_24.
Axiom proof_of_p093_encode_entail_wit_2_25 : p093_encode_entail_wit_2_25.
Axiom proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Axiom proof_of_p093_encode_partial_solve_wit_1_pure : p093_encode_partial_solve_wit_1_pure.
Axiom proof_of_p093_encode_partial_solve_wit_1 : p093_encode_partial_solve_wit_1.
Axiom proof_of_p093_encode_partial_solve_wit_2_pure : p093_encode_partial_solve_wit_2_pure.
Axiom proof_of_p093_encode_partial_solve_wit_2 : p093_encode_partial_solve_wit_2.
Axiom proof_of_p093_encode_partial_solve_wit_3 : p093_encode_partial_solve_wit_3.
Axiom proof_of_p093_encode_partial_solve_wit_4 : p093_encode_partial_solve_wit_4.
Axiom proof_of_p093_encode_partial_solve_wit_5 : p093_encode_partial_solve_wit_5.
Axiom proof_of_p093_encode_partial_solve_wit_6 : p093_encode_partial_solve_wit_6.
Axiom proof_of_p093_encode_partial_solve_wit_7 : p093_encode_partial_solve_wit_7.
Axiom proof_of_p093_encode_partial_solve_wit_8 : p093_encode_partial_solve_wit_8.
Axiom proof_of_p093_encode_partial_solve_wit_9 : p093_encode_partial_solve_wit_9.
Axiom proof_of_p093_encode_partial_solve_wit_10 : p093_encode_partial_solve_wit_10.
Axiom proof_of_p093_encode_partial_solve_wit_11 : p093_encode_partial_solve_wit_11.
Axiom proof_of_p093_encode_partial_solve_wit_12 : p093_encode_partial_solve_wit_12.
Axiom proof_of_p093_encode_partial_solve_wit_13 : p093_encode_partial_solve_wit_13.
Axiom proof_of_p093_encode_partial_solve_wit_14 : p093_encode_partial_solve_wit_14.
Axiom proof_of_p093_encode_partial_solve_wit_15 : p093_encode_partial_solve_wit_15.
Axiom proof_of_p093_encode_partial_solve_wit_16 : p093_encode_partial_solve_wit_16.
Axiom proof_of_p093_encode_partial_solve_wit_17 : p093_encode_partial_solve_wit_17.
Axiom proof_of_p093_encode_partial_solve_wit_18 : p093_encode_partial_solve_wit_18.
Axiom proof_of_p093_encode_partial_solve_wit_19 : p093_encode_partial_solve_wit_19.
Axiom proof_of_p093_encode_partial_solve_wit_20 : p093_encode_partial_solve_wit_20.
Axiom proof_of_p093_encode_partial_solve_wit_21 : p093_encode_partial_solve_wit_21.
Axiom proof_of_p093_encode_partial_solve_wit_22 : p093_encode_partial_solve_wit_22.
Axiom proof_of_p093_encode_partial_solve_wit_23 : p093_encode_partial_solve_wit_23.
Axiom proof_of_p093_encode_partial_solve_wit_24 : p093_encode_partial_solve_wit_24.
Axiom proof_of_p093_encode_partial_solve_wit_25 : p093_encode_partial_solve_wit_25.
Axiom proof_of_p093_encode_partial_solve_wit_26 : p093_encode_partial_solve_wit_26.
Axiom proof_of_p093_encode_partial_solve_wit_27 : p093_encode_partial_solve_wit_27.
Axiom proof_of_p093_encode_partial_solve_wit_28 : p093_encode_partial_solve_wit_28.
Axiom proof_of_p093_encode_partial_solve_wit_29 : p093_encode_partial_solve_wit_29.

End VC_Correct.
