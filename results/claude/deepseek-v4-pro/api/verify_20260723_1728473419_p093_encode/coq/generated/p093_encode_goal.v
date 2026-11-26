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
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p093_encode_safety_wit_2 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p093_encode_safety_wit_3 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p093_encode_safety_wit_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p093_encode_safety_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 )) ”
.

Definition p093_encode_safety_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p093_encode_safety_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_10 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_11 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p093_encode_safety_wit_12 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p093_encode_safety_wit_13 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_14 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 )) ”
.

Definition p093_encode_safety_wit_15 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p093_encode_safety_wit_16 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_17 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_18 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_19 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_20 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p093_encode_safety_wit_21 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_22 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_23 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_24 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_25 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_26 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_27 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_28 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_29 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (69 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 69) ”
.

Definition p093_encode_safety_wit_30 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_31 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_32 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_33 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_34 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_35 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_36 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_37 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_38 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (73 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 73) ”
.

Definition p093_encode_safety_wit_39 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_40 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_41 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_42 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_43 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_44 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_45 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_46 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_47 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (79 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 79) ”
.

Definition p093_encode_safety_wit_48 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_49 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_50 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_51 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_52 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_53 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_54 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_55 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_56 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (85 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 85) ”
.

Definition p093_encode_safety_wit_57 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_58 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_59 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_60 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_61 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_62 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_63 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_64 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_65 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p093_encode_safety_wit_66 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_67 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_68 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_69 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_70 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_71 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_72 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_73 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_74 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p093_encode_safety_wit_75 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_76 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_77 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_78 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_79 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_80 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_81 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_82 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_83 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition p093_encode_safety_wit_84 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_85 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_86 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_87 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_88 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_89 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_90 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_91 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_92 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (111 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 111) ”
.

Definition p093_encode_safety_wit_93 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_94 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_95 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_96 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_97 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_98 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_99 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_100 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_101 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (117 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 117) ”
.

Definition p093_encode_safety_wit_102 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_103 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_104 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_105 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ False ”
.

Definition p093_encode_safety_wit_106 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_107 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_108 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_109 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_110 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_111 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_112 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_113 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_114 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_115 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_116 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_117 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_118 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_119 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_120 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_121 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_122 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_123 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_124 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) ”
.

Definition p093_encode_safety_wit_125 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> ((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p093_encode_safety_wit_126 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_127 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_128 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_129 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_130 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_131 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_132 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_133 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_134 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_135 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_136 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_137 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_138 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_139 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_140 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p093_encode_safety_wit_141 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "message" ) )) # Ptr  |-> message)
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p093_encode_entail_wit_1 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (retval_2 = len) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 out_prefix )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
.

Definition p093_encode_entail_wit_2_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_2 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((signed_last_nbits ((Znth i (app (l) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_10 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_11 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_12 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_13 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_14 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_entail_wit_2_15 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix_2) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix_2) ((cons ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) + 2 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_prefix )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
.

Definition p093_encode_return_wit_1 := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((Znth (k_3) (out_prefix) (0)) = (encode_char ((Znth (k_3) (l) (0)))))) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < len)) -> ((Znth (k_4) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app (out_prefix) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (len + 1 ) (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_93_spec l out_l ) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p093_encode_partial_solve_wit_1_pure := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p093_encode_partial_solve_wit_1_aux := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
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
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p093_encode_partial_solve_wit_1 := p093_encode_partial_solve_wit_1_pure -> p093_encode_partial_solve_wit_1_aux.

Definition p093_encode_partial_solve_wit_2_pure := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "message" ) )) # Ptr  |-> message_pre)
|--
  “ ((retval + 1 ) > 0) ”
.

Definition p093_encode_partial_solve_wit_2_aux := 
forall (message_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_93_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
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
  &&  (CharArray.full message_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p093_encode_partial_solve_wit_2 := p093_encode_partial_solve_wit_2_pure -> p093_encode_partial_solve_wit_2_aux.

Definition p093_encode_partial_solve_wit_3 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((message + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i message i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition p093_encode_partial_solve_wit_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 117) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 111) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 105) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 97) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 85) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 79) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 73) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 69) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_10 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_11 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_12 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_13 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_14 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_15 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) = 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) - 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_16 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_17 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_18 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) = 117) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 111) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 105) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 101) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 97) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 85) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 79) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 73) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 69) ” 
  &&  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 32 ) <> 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
.

Definition p093_encode_partial_solve_wit_19 := 
forall (len: Z) (l: (@list Z)) (out: Z) (message: Z) (out_prefix: (@list Z)) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ ((Zlength (out_prefix)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_prefix) (0)) = (encode_char ((Znth (k) (l) (0)))))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((out + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full message (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_prefix )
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

End VC_Correct.
