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
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p050_decode_shift -----*)

Definition p050_decode_shift_safety_wit_1 := 
forall (len: Z) (l: (@list Z)) (s: Z) (retval: Z) ,
  “ (retval = (Zlength (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((97 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 122))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p050_decode_shift_safety_wit_2 := 
forall (len: Z) (l: (@list Z)) (s: Z) (retval: Z) ,
  “ (retval = (Zlength (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((97 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 122))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p050_decode_shift_safety_wit_3 := 
forall (len: Z) (l: (@list Z)) (s: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= ((Zlength (l)) + 1 )) ” 
  &&  “ (retval = (Zlength (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((97 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 122))) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p050_decode_shift_safety_wit_4 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) ”
.

Definition p050_decode_shift_safety_wit_5 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 ) - 97 ) <> (INT_MIN)) \/ (26 <> (-1))) ” 
  &&  “ (26 <> 0) ”
.

Definition p050_decode_shift_safety_wit_6 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 ) - 97 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 ) - 97 )) ”
.

Definition p050_decode_shift_safety_wit_7 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 )) ”
.

Definition p050_decode_shift_safety_wit_8 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (21 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 21) ”
.

Definition p050_decode_shift_safety_wit_9 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p050_decode_shift_safety_wit_10 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (26 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 26) ”
.

Definition p050_decode_shift_safety_wit_11 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p050_decode_shift_safety_wit_12 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full out (i + 1 ) (app (out0) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p050_decode_shift_safety_wit_13 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p050_decode_shift_entail_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((97 <= (Znth (k_3) (l) (0))) /\ ((Znth (k_3) (l) (0)) <= 122))) ”
  &&  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((97 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 122))) ”
  &&  (CharArray.full s_pre ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p050_decode_shift_entail_wit_2 := 
forall (len: Z) (l: (@list Z)) (s: Z) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= ((Zlength (l)) + 1 )) ” 
  &&  “ (retval_2 = (Zlength (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (l)))) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < (Zlength (l)))) -> ((97 <= (Znth (k_4) (l) (0))) /\ ((Znth (k_4) (l) (0)) <= 122))) ”
  &&  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  EX (out0: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = 0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 0)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full retval 0 out0 )
  **  (CharArray.undef_seg retval 0 (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p050_decode_shift_entail_wit_3 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0_2: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0_2)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0_2) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0_2) (0)))) /\ ((Znth (k_2) (out0_2) (0)) <= 122))) ”
  &&  (CharArray.full out (i + 1 ) (app (out0_2) ((cons ((signed_last_nbits ((((((Znth i (app (l) ((cons (0) (nil)))) 0) + 21 ) - 97 ) % ( 26 ) ) + 97 )) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out0: (@list Z)) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = (i + 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i + 1 ))) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full out (i + 1 ) out0 )
  **  (CharArray.undef_seg out (i + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p050_decode_shift_return_wit_1 := 
forall (s_pre: Z) (len: Z) (l: (@list Z)) (s: Z) (out_2: Z) (out0: (@list Z)) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((97 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < i)) -> ((((Znth (k_3) (out0) (0)) = (((((Znth (k_3) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_3) (out0) (0)))) /\ ((Znth (k_3) (out0) (0)) <= 122))) ”
  &&  (CharArray.full out_2 (i + 1 ) (app (out0) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out_2 (len + 1 ) (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out: (@list Z)) ,
  “ (out_2 <> 0) ” 
  &&  “ ((Zlength (out)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((((Znth (k) (out) (0)) = (((((Znth (k) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k) (out) (0)))) /\ ((Znth (k) (out) (0)) <= 122))) ”
  &&  (CharArray.full out_2 (len + 1 ) (app (out) ((cons (0) (nil)))) )
  **  (CharArray.full s_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p050_decode_shift_partial_solve_wit_1_pure := 
forall (len: Z) (l: (@list Z)) (s: Z) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (l)))) -> ((97 <= (Znth (k_3) (l) (0))) /\ ((Znth (k_3) (l) (0)) <= 122))) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = (Zlength (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p050_decode_shift_partial_solve_wit_1_aux := 
forall (len: Z) (l: (@list Z)) (s: Z) ,
  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (l)))) -> ((97 <= (Znth (k_3) (l) (0))) /\ ((Znth (k_3) (l) (0)) <= 122))) ”
  &&  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = (Zlength (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (Zlength (l)))) -> ((97 <= (Znth (k_3) (l) (0))) /\ ((Znth (k_3) (l) (0)) <= 122))) ”
  &&  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p050_decode_shift_partial_solve_wit_1 := p050_decode_shift_partial_solve_wit_1_pure -> p050_decode_shift_partial_solve_wit_1_aux.

Definition p050_decode_shift_partial_solve_wit_2_pure := 
forall (len: Z) (l: (@list Z)) (s: Z) (retval: Z) ,
  “ (retval = (Zlength (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((97 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 122))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition p050_decode_shift_partial_solve_wit_2_aux := 
forall (len: Z) (l: (@list Z)) (s: Z) (retval: Z) ,
  “ (retval = (Zlength (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((97 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 122))) ”
  &&  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((Zlength (l)) + 1 )) ” 
  &&  “ (retval = (Zlength (l))) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX - 1 )) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((97 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 122))) ”
  &&  (CharArray.full s ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p050_decode_shift_partial_solve_wit_2 := p050_decode_shift_partial_solve_wit_2_pure -> p050_decode_shift_partial_solve_wit_2_aux.

Definition p050_decode_shift_partial_solve_wit_3 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (((s + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
.

Definition p050_decode_shift_partial_solve_wit_4 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i out0 )
.

Definition p050_decode_shift_partial_solve_wit_5 := 
forall (len: Z) (l: (@list Z)) (s: Z) (out: Z) (out0: (@list Z)) (i: Z) ,
  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (CharArray.full out i out0 )
  **  (CharArray.undef_seg out i (len + 1 ) )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i >= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((97 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 122))) ” 
  &&  “ ((Zlength (out0)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((Znth (k_2) (out0) (0)) = (((((Znth (k_2) (l) (0)) + 21 ) - 97 ) % ( 26 ) ) + 97 )) /\ (97 <= (Znth (k_2) (out0) (0)))) /\ ((Znth (k_2) (out0) (0)) <= 122))) ”
  &&  (((out + (len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out len i (len + 1 ) )
  **  (CharArray.full out i out0 )
  **  (CharArray.full s (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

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
Axiom proof_of_p050_decode_shift_entail_wit_3 : p050_decode_shift_entail_wit_3.
Axiom proof_of_p050_decode_shift_return_wit_1 : p050_decode_shift_return_wit_1.
Axiom proof_of_p050_decode_shift_partial_solve_wit_1_pure : p050_decode_shift_partial_solve_wit_1_pure.
Axiom proof_of_p050_decode_shift_partial_solve_wit_1 : p050_decode_shift_partial_solve_wit_1.
Axiom proof_of_p050_decode_shift_partial_solve_wit_2_pure : p050_decode_shift_partial_solve_wit_2_pure.
Axiom proof_of_p050_decode_shift_partial_solve_wit_2 : p050_decode_shift_partial_solve_wit_2.
Axiom proof_of_p050_decode_shift_partial_solve_wit_3 : p050_decode_shift_partial_solve_wit_3.
Axiom proof_of_p050_decode_shift_partial_solve_wit_4 : p050_decode_shift_partial_solve_wit_4.
Axiom proof_of_p050_decode_shift_partial_solve_wit_5 : p050_decode_shift_partial_solve_wit_5.

End VC_Correct.
