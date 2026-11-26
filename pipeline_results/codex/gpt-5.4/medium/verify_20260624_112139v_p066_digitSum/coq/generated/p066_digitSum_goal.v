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

(*----- Function p066_digitSum -----*)

Definition p066_digitSum_safety_wit_1 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "ret" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p066_digitSum_safety_wit_2 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p066_digitSum_safety_wit_3 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p066_digitSum_safety_wit_4 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p066_digitSum_safety_wit_5 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((ret + (Znth i (app (l) ((cons (0) (nil)))) 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (ret + (Znth i (app (l) ((cons (0) (nil)))) 0) )) ”
.

Definition p066_digitSum_safety_wit_6 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p066_digitSum_safety_wit_7 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> ret)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p066_digitSum_safety_wit_8 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ret" ) )) # Int  |-> (ret + (Znth i (app (l) ((cons (0) (nil)))) 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p066_digitSum_entail_wit_1 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "len" ) )) # Int  |-> retval)
|--
  EX (u: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (u)) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (0 = (sum (u))) ”
  &&  ((( &( "len" ) )) # Int  |-> n)
  **  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p066_digitSum_entail_wit_2_1 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u_2: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u_2) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u_2) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u_2))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (u: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((Zlength (u)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ ((ret + (Znth i (app (l) ((cons (0) (nil)))) 0) ) = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p066_digitSum_entail_wit_2_2 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u_2: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u_2) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u_2) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u_2))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (u: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((Zlength (u)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p066_digitSum_entail_wit_2_3 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u_2: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u_2) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u_2) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u_2))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (u: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((Zlength (u)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p066_digitSum_return_wit_1 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u_2: (@list Z)) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u_2)) = i) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((((65 <= (Znth (k_2) (l) (0))) /\ ((Znth (k_2) (l) (0)) <= 90)) /\ ((Znth (k_2) (u_2) (0)) = (Znth (k_2) (l) (0)))) \/ ((((Znth (k_2) (l) (0)) < 65) \/ ((Znth (k_2) (l) (0)) > 90)) /\ ((Znth (k_2) (u_2) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u_2))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (u: (@list Z)) ,
  “ ((Zlength (u)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p066_digitSum_partial_solve_wit_1_pure := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "ret" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p066_digitSum_partial_solve_wit_1_aux := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p066_digitSum_partial_solve_wit_1 := p066_digitSum_partial_solve_wit_1_pure -> p066_digitSum_partial_solve_wit_1_aux.

Definition p066_digitSum_partial_solve_wit_2 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p066_digitSum_partial_solve_wit_3 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p066_digitSum_partial_solve_wit_4 := 
forall (s_pre: Z) (n: Z) (l: (@list Z)) (ret: Z) (u: (@list Z)) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (CharArray.full s_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((90 * n ) <= INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ ((Zlength (u)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((((65 <= (Znth (k) (l) (0))) /\ ((Znth (k) (l) (0)) <= 90)) /\ ((Znth (k) (u) (0)) = (Znth (k) (l) (0)))) \/ ((((Znth (k) (l) (0)) < 65) \/ ((Znth (k) (l) (0)) > 90)) /\ ((Znth (k) (u) (0)) = 0)))) ” 
  &&  “ (ret = (sum (u))) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p066_digitSum_safety_wit_1 : p066_digitSum_safety_wit_1.
Axiom proof_of_p066_digitSum_safety_wit_2 : p066_digitSum_safety_wit_2.
Axiom proof_of_p066_digitSum_safety_wit_3 : p066_digitSum_safety_wit_3.
Axiom proof_of_p066_digitSum_safety_wit_4 : p066_digitSum_safety_wit_4.
Axiom proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Axiom proof_of_p066_digitSum_safety_wit_6 : p066_digitSum_safety_wit_6.
Axiom proof_of_p066_digitSum_safety_wit_7 : p066_digitSum_safety_wit_7.
Axiom proof_of_p066_digitSum_safety_wit_8 : p066_digitSum_safety_wit_8.
Axiom proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Axiom proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Axiom proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Axiom proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Axiom proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Axiom proof_of_p066_digitSum_partial_solve_wit_1_pure : p066_digitSum_partial_solve_wit_1_pure.
Axiom proof_of_p066_digitSum_partial_solve_wit_1 : p066_digitSum_partial_solve_wit_1.
Axiom proof_of_p066_digitSum_partial_solve_wit_2 : p066_digitSum_partial_solve_wit_2.
Axiom proof_of_p066_digitSum_partial_solve_wit_3 : p066_digitSum_partial_solve_wit_3.
Axiom proof_of_p066_digitSum_partial_solve_wit_4 : p066_digitSum_partial_solve_wit_4.

End VC_Correct.
