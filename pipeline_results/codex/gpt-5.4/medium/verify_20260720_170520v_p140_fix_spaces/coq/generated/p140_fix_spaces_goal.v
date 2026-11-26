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
Require Import p140_fix_spaces.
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

(*----- Function p140_fix_spaces -----*)

Definition p140_fix_spaces_safety_wit_1 := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_2 := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_3 := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_4 := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  ((( &( "spacelen" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_5 := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_6 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p140_fix_spaces_safety_wit_7 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ ((spacelen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (spacelen + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_8 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_9 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_10 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_11 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_12 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_13 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_14 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_15 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_16 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_17 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_18 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_chars) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (((k + 1 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((k + 1 ) + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_19 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_chars) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_20 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_21 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_22 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_23 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_24 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_25 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_26 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_chars) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> ((k + 1 ) + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_27 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_safety_wit_28 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (flushed_prefix: (@list Z)) (out_mid: (@list Z)) (i: Z) (k: Z) (c: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (c = (Znth (i) (text_chars) (0))) ” 
  &&  “ (c <> 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons (c) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_mid) ((cons ((signed_last_nbits (c) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_29 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (flushed_prefix: (@list Z)) (out_mid: (@list Z)) (i: Z) (k: Z) (c: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (c = (Znth (i) (text_chars) (0))) ” 
  &&  “ (c <> 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons (c) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_mid) ((cons ((signed_last_nbits (c) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_30 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (flushed_prefix: (@list Z)) (out_mid: (@list Z)) (i: Z) (k: Z) (c: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (c = (Znth (i) (text_chars) (0))) ” 
  &&  “ (c <> 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons (c) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_mid) ((cons ((signed_last_nbits (c) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_31 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> (spacelen + 1 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_32 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_33 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_34 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_35 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_36 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_37 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_38 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_39 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_40 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars: (@list Z)) (k: Z) (out: Z) ,
  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (95 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 95) ”
.

Definition p140_fix_spaces_safety_wit_41 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars: (@list Z)) (k: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_42 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars: (@list Z)) (k: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_43 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p140_fix_spaces_safety_wit_44 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p140_fix_spaces_safety_wit_45 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p140_fix_spaces_safety_wit_46 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p140_fix_spaces_safety_wit_47 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars: (@list Z)) (k: Z) (out: Z) ,
  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p140_fix_spaces_entail_wit_1 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ ((n + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (text_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_entail_wit_2 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (text: Z) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval_2 = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval_2)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  EX (out_chars: (@list Z))  (prefix: (@list Z))  (pending: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (0) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = 0) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = 0) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = 0) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "text" ) )) # Ptr  |-> text_pre)
  **  ((( &( "len" ) )) # Int  |-> n)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 out_chars )
  **  (CharArray.undef_seg retval 0 (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_3_1 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  EX (out_mid: (@list Z))  (flushed_prefix: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) = (Znth (i) (text_chars) (0))) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 0) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons ((Znth i (app (text_chars) ((cons (0) (nil)))) 0)) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_mid )
  **  (CharArray.undef_seg out k (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_3_2 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
|--
  EX (out_mid: (@list Z))  (flushed_prefix: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) = (Znth (i) (text_chars) (0))) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 0) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons ((Znth i (app (text_chars) ((cons (0) (nil)))) 0)) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = (k + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (k + 1 ))) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) out_mid )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_3_3 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out ((k + 1 ) + 1 ) (app ((app (out_chars) ((cons (95) (nil))))) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
|--
  EX (out_mid: (@list Z))  (flushed_prefix: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= ((k + 1 ) + 1 )) ” 
  &&  “ (((k + 1 ) + 1 ) <= i) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) = (Znth (i) (text_chars) (0))) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 0) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons ((Znth i (app (text_chars) ((cons (0) (nil)))) 0)) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = ((k + 1 ) + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < ((k + 1 ) + 1 ))) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out ((k + 1 ) + 1 ) out_mid )
  **  (CharArray.undef_seg out ((k + 1 ) + 1 ) (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_3_4 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "spacelen" ) )) # Int  |-> 0)
|--
  EX (out_mid: (@list Z))  (flushed_prefix: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= i) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) = (Znth (i) (text_chars) (0))) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 0) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons ((Znth i (app (text_chars) ((cons (0) (nil)))) 0)) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = (k + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (k + 1 ))) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) out_mid )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_4_1 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars_2: (@list Z)) (prefix_2: (@list Z)) (pending_2: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) = 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix_2) ((app (pending_2) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix_2)) + (Zlength (pending_2)) ) = i) ” 
  &&  “ (AllSpaces pending_2 ) ” 
  &&  “ ((Zlength (pending_2)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix_2 out_chars_2 ) ” 
  &&  “ ((Zlength (out_chars_2)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars_2) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars_2 )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  EX (out_chars: (@list Z))  (prefix: (@list Z))  (pending: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= (i + 1 )) ” 
  &&  “ (0 <= (spacelen + 1 )) ” 
  &&  “ ((spacelen + 1 ) <= (i + 1 )) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = (i + 1 )) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = (spacelen + 1 )) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_4_2 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (flushed_prefix: (@list Z)) (out_mid: (@list Z)) (i: Z) (k: Z) (c: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (c = (Znth (i) (text_chars) (0))) ” 
  &&  “ (c <> 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons (c) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = k) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_mid) ((cons ((signed_last_nbits (c) (8))) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z))  (prefix: (@list Z))  (pending: (@list Z))  (spacelen: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= (i + 1 )) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = (i + 1 )) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = (k + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (k + 1 ))) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) out_chars )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_5 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars_2: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars_2 ) ” 
  &&  “ ((Zlength (out_chars_2)) = k) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < k)) -> ((Znth (t_2) (out_chars_2) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars_2) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = (k + 1 )) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (k + 1 ))) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) out_chars )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_6_1 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars_2: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars_2 ) ” 
  &&  “ ((Zlength (out_chars_2)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars_2) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars_2) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = (k + 1 )) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) out_chars )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_6_2 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars_2: (@list Z)) (k: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars_2)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars_2) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars_2) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = (k + 1 )) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) out_chars )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_6_3 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars_2: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars_2 ) ” 
  &&  “ ((Zlength (out_chars_2)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars_2) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars_2) ((cons (45) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = (k + 1 )) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (k + 1 ) out_chars )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_6_4 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars_2: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen <= 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars_2 ) ” 
  &&  “ ((Zlength (out_chars_2)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars_2) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen)
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars_2 )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  EX (out_chars: (@list Z)) ,
  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
.

Definition p140_fix_spaces_entail_wit_7 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars_2: (@list Z)) (k: Z) (out: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars_2)) = k) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  EX (i_addr_v: Z)  (spacelen_addr_v: Z)  (k_addr_v: Z)  (out_chars: (@list Z)) ,
  “ (0 <= (Zlength (out_chars))) ” 
  &&  “ ((Zlength (out_chars)) <= n) ” 
  &&  “ (k = (Zlength (out_chars))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (Zlength (out_chars)))) -> ((Znth (t) (out_chars) (0)) <> 0)) ” 
  &&  “ (FixSpacesOutput text_chars out_chars ) ”
  &&  ((( &( "k" ) )) # Int  |-> k_addr_v)
  **  ((( &( "spacelen" ) )) # Int  |-> spacelen_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  (CharArray.full out ((Zlength (out_chars)) + 1 ) (app (out_chars) ((cons (0) (nil)))) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_return_wit_1 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars_2: (@list Z)) (k_2: Z) (out_addr_v: Z) (k_addr_v: Z) (text: Z) ,
  “ (0 <= (Zlength (out_chars_2))) ” 
  &&  “ ((Zlength (out_chars_2)) <= n) ” 
  &&  “ (k_2 = (Zlength (out_chars_2))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (Zlength (out_chars_2)))) -> ((Znth (t) (out_chars_2) (0)) <> 0)) ” 
  &&  “ (FixSpacesOutput text_chars out_chars_2 ) ”
  &&  ((( &( "k" ) )) # Int  |-> k_addr_v)
  **  (CharArray.full out_addr_v ((Zlength (out_chars_2)) + 1 ) (app (out_chars_2) ((cons (0) (nil)))) )
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (0 <= (Zlength (out_chars))) ” 
  &&  “ ((Zlength (out_chars)) <= n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_chars)))) -> ((Znth (k) (out_chars) (0)) <> 0)) ” 
  &&  “ (FixSpacesOutput text_chars out_chars ) ”
  &&  (CharArray.full out_addr_v ((Zlength (out_chars)) + 1 ) (app (out_chars) ((cons (0) (nil)))) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_1_pure := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (text_chars) (0)) <> 0)) ”
  &&  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "text" ) )) # Ptr  |-> text)
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
.

Definition p140_fix_spaces_partial_solve_wit_1_aux := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (text_chars) (0)) <> 0)) ”
  &&  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (text_chars) (0)) <> 0)) ”
  &&  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_1 := p140_fix_spaces_partial_solve_wit_1_pure -> p140_fix_spaces_partial_solve_wit_1_aux.

Definition p140_fix_spaces_partial_solve_wit_2_pure := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "text" ) )) # Ptr  |-> text)
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition p140_fix_spaces_partial_solve_wit_2_aux := 
forall (n: Z) (text_chars: (@list Z)) (text: Z) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (text_chars)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (text_chars) (0)) <> 0)) ”
  &&  (CharArray.full text (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_2 := p140_fix_spaces_partial_solve_wit_2_pure -> p140_fix_spaces_partial_solve_wit_2_aux.

Definition p140_fix_spaces_partial_solve_wit_3 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((text_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (text_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i text_pre i 0 (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
.

Definition p140_fix_spaces_partial_solve_wit_4 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
.

Definition p140_fix_spaces_partial_solve_wit_5 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
.

Definition p140_fix_spaces_partial_solve_wit_6 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.undef_seg out (k + 1 ) (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((out + ((k + 1 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + 1 ) (k + 1 ) (n + 1 ) )
  **  (CharArray.full out (k + 1 ) (app (out_chars) ((cons (95) (nil)))) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
.

Definition p140_fix_spaces_partial_solve_wit_7 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ ((Znth i (app (text_chars) ((cons (0) (nil)))) 0) <> 32) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
.

Definition p140_fix_spaces_partial_solve_wit_8 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (flushed_prefix: (@list Z)) (out_mid: (@list Z)) (i: Z) (k: Z) (c: Z) (out: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (c = (Znth (i) (text_chars) (0))) ” 
  &&  “ (c <> 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons (c) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_mid )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (c = (Znth (i) (text_chars) (0))) ” 
  &&  “ (c <> 0) ” 
  &&  “ (c <> 32) ” 
  &&  “ (text_chars = (app (flushed_prefix) ((cons (c) ((sublist ((i + 1 )) (n) (text_chars))))))) ” 
  &&  “ ((Zlength (flushed_prefix)) = i) ” 
  &&  “ (FixSpacesOutput flushed_prefix out_mid ) ” 
  &&  “ ((Zlength (out_mid)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_mid) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_mid )
.

Definition p140_fix_spaces_partial_solve_wit_9 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
.

Definition p140_fix_spaces_partial_solve_wit_10 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen = 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
.

Definition p140_fix_spaces_partial_solve_wit_11 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars: (@list Z)) (k: Z) (out: Z) ,
  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
.

Definition p140_fix_spaces_partial_solve_wit_12 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out: Z) (out_chars: (@list Z)) (prefix: (@list Z)) (pending: (@list Z)) (spacelen: Z) (k: Z) (i: Z) ,
  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (spacelen > 2) ” 
  &&  “ (spacelen <> 2) ” 
  &&  “ (spacelen <> 1) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= i) ” 
  &&  “ (0 <= spacelen) ” 
  &&  “ (spacelen <= i) ” 
  &&  “ (text_chars = (app (prefix) ((app (pending) ((sublist (i) (n) (text_chars))))))) ” 
  &&  “ (((Zlength (prefix)) + (Zlength (pending)) ) = i) ” 
  &&  “ (AllSpaces pending ) ” 
  &&  “ ((Zlength (pending)) = spacelen) ” 
  &&  “ (FixSpacesOutput prefix out_chars ) ” 
  &&  “ ((Zlength (out_chars)) = k) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < k)) -> ((Znth (t) (out_chars) (0)) <> 0)) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
.

Definition p140_fix_spaces_partial_solve_wit_13 := 
forall (text_pre: Z) (n: Z) (text_chars: (@list Z)) (out_chars: (@list Z)) (k: Z) (out: Z) ,
  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ”
  &&  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
  **  (CharArray.undef_seg out k (n + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < (n + 1 )) ” 
  &&  “ ((Zlength (out_chars)) = k) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (n + 1 ) )
  **  (CharArray.full text_pre (n + 1 ) (app (text_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out k out_chars )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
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
Axiom proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Axiom proof_of_p140_fix_spaces_entail_wit_2 : p140_fix_spaces_entail_wit_2.
Axiom proof_of_p140_fix_spaces_entail_wit_3_1 : p140_fix_spaces_entail_wit_3_1.
Axiom proof_of_p140_fix_spaces_entail_wit_3_2 : p140_fix_spaces_entail_wit_3_2.
Axiom proof_of_p140_fix_spaces_entail_wit_3_3 : p140_fix_spaces_entail_wit_3_3.
Axiom proof_of_p140_fix_spaces_entail_wit_3_4 : p140_fix_spaces_entail_wit_3_4.
Axiom proof_of_p140_fix_spaces_entail_wit_4_1 : p140_fix_spaces_entail_wit_4_1.
Axiom proof_of_p140_fix_spaces_entail_wit_4_2 : p140_fix_spaces_entail_wit_4_2.
Axiom proof_of_p140_fix_spaces_entail_wit_5 : p140_fix_spaces_entail_wit_5.
Axiom proof_of_p140_fix_spaces_entail_wit_6_1 : p140_fix_spaces_entail_wit_6_1.
Axiom proof_of_p140_fix_spaces_entail_wit_6_2 : p140_fix_spaces_entail_wit_6_2.
Axiom proof_of_p140_fix_spaces_entail_wit_6_3 : p140_fix_spaces_entail_wit_6_3.
Axiom proof_of_p140_fix_spaces_entail_wit_6_4 : p140_fix_spaces_entail_wit_6_4.
Axiom proof_of_p140_fix_spaces_entail_wit_7 : p140_fix_spaces_entail_wit_7.
Axiom proof_of_p140_fix_spaces_return_wit_1 : p140_fix_spaces_return_wit_1.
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

End VC_Correct.
