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

(*----- Function is_pal_suffix -----*)

Definition is_pal_suffix_safety_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition is_pal_suffix_safety_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_3 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (start_pre = n_pre) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |-> (n_pre - 1 ))
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_4 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_pal_suffix_safety_wit_5 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition is_pal_suffix_safety_wit_6 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_7 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition is_pal_suffix_safety_wit_8 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_9 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ (i >= j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_entail_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (start_pre <> n_pre) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= start_pre) ” 
  &&  “ (start_pre <= ((n_pre - 1 ) + 1 )) ” 
  &&  “ ((n_pre - 1 ) < n_pre) ” 
  &&  “ ((start_pre + (n_pre - 1 ) ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < start_pre) \/ ((n_pre - 1 ) < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((j - 1 ) + 1 )) ” 
  &&  “ ((j - 1 ) < n_pre) ” 
  &&  “ (((i + 1 ) + (j - 1 ) ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < (i + 1 )) \/ ((j - 1 ) < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_return_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (k_2: Z) (j: Z) (i: Z) ,
  “ (i >= j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n_pre - start_pre ))) -> ((((start_pre + k_3 ) < i) \/ (j < (start_pre + k_3 ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((1 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n_pre - start_pre ))) /\ ((Znth ((start_pre + k_2 )) (l) (0)) <> (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (1 = 0) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((1 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n_pre - start_pre ))) /\ ((Znth ((start_pre + k_2 )) (l) (0)) <> (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (1 = 1) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition is_pal_suffix_return_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (k_2: Z) (j: Z) (i: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n_pre - start_pre ))) -> ((((start_pre + k_3 ) < i) \/ (j < (start_pre + k_3 ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ ((0 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((0 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n_pre - start_pre ))) /\ ((Znth ((start_pre + k_2 )) (l) (0)) <> (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (0 = 0) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ ((0 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((0 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n_pre - start_pre ))) /\ ((Znth ((start_pre + k_2 )) (l) (0)) <> (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (0 = 1) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition is_pal_suffix_return_wit_3 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (k_2: Z) ,
  “ (start_pre = n_pre) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((1 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n_pre - start_pre ))) /\ ((Znth ((start_pre + k_2 )) (l) (0)) <> (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (1 = 0) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ ((1 = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((1 = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n_pre - start_pre ))) /\ ((Znth ((start_pre + k_2 )) (l) (0)) <> (Znth (((n_pre - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (1 = 1) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition is_pal_suffix_partial_solve_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_partial_solve_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (j: Z) (i: Z) ,
  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ (start_pre <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((i + j ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (n_pre - start_pre ))) -> ((((start_pre + k ) < i) \/ (j < (start_pre + k ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0))))) ”
  &&  (((s_pre + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre j 0 (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

(*----- Function p010_make_palindrome -----*)

Definition p010_make_palindrome_safety_wit_1 := 
forall (n: Z) (l: (@list Z)) (str: Z) (len: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ (len = n) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_2 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - t ))) /\ ((Znth ((t + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_3 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - t ))) /\ ((Znth ((t + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_4 := 
forall (str_pre: Z) (l: (@list Z)) (k_3: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_5 := 
forall (str_pre: Z) (l: (@list Z)) (k_3: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_6 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - t ))) /\ ((Znth ((t + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_7 := 
forall (str_pre: Z) (l: (@list Z)) (k_3: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_8 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (i: Z) (n: Z) (best: Z) (ok: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((ok = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((ok = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (ok = 1) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_9 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (i: Z) (n: Z) (best: Z) (ok: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((ok = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((ok = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (ok = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_10 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (i: Z) (n: Z) (best: Z) (ok: Z) ,
  “ (ok <> 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((ok = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((ok = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (ok = 1) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_11 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (i: Z) (n: Z) (best: Z) (ok: Z) ,
  “ (ok = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((ok = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((ok = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (ok = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_12 := 
forall (str_pre: Z) (l: (@list Z)) (k_3: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_13 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (i: Z) (n: Z) (best: Z) (ok: Z) ,
  “ (ok <> 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((ok = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((ok = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (ok = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_14 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (i: Z) (n: Z) (best: Z) (ok: Z) ,
  “ (ok = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((ok = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((ok = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (ok = 1) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_15 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - t ))) /\ ((Znth ((t + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_16 := 
forall (str_pre: Z) (l: (@list Z)) (k_3: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_17 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - t ))) /\ ((Znth ((t + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_18 := 
forall (str_pre: Z) (l: (@list Z)) (n: Z) (i: Z) (best: Z) ,
  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((n + best ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + best )) ”
.

Definition p010_make_palindrome_safety_wit_19 := 
forall (str_pre: Z) (l: (@list Z)) (n: Z) (i: Z) (best: Z) ,
  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + best ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + best ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + best ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_20 := 
forall (str_pre: Z) (l: (@list Z)) (n: Z) (i: Z) (best: Z) ,
  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + best ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_21 := 
forall (str_pre: Z) (l: (@list Z)) (n: Z) (i: Z) (best: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  (CharArray.undef_full retval ((n + best ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_len" ) )) # Int  |-> (n + best ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_22 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_23 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_24 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ ((n + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + k )) ”
.

Definition p010_make_palindrome_safety_wit_25 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (((best - 1 ) - k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((best - 1 ) - k )) ”
.

Definition p010_make_palindrome_safety_wit_26 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ ((best - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (best - 1 )) ”
.

Definition p010_make_palindrome_safety_wit_27 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_28 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((n + k ) + 1 ) (app ((app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l))))))))) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out ((n + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_29 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_entail_wit_1 := 
forall (str_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (len: Z) ,
  “ (len = n) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_2 := 
forall (str_pre: Z) (n: Z) (l: (@list Z)) (str: Z) (len: Z) (retval: Z) (k_4: Z) (k_3: Z) ,
  “ (retval = len) ” 
  &&  “ (len = n) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < len)) -> ((Znth (k_5) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (((2 * retval ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 0) ” 
  &&  “ ((Zlength (l)) = retval) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (((2 * retval ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (retval - retval ))) -> ((Znth ((retval + k_2 )) (l) (0)) = (Znth (((retval - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < retval)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (retval - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((retval - 1 ) - k_3 )) (l) (0))))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (((2 * retval ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 0) ” 
  &&  “ ((Zlength (l)) = retval) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (((2 * retval ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < 0)) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (retval - t_2 ))) /\ ((Znth ((t_2 + k_4 )) (l) (0)) <> (Znth (((retval - 1 ) - k_4 )) (l) (0))))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (((2 * retval ) + 1 ) < INT_MAX) ” 
  &&  “ (retval = retval) ” 
  &&  “ ((Zlength (l)) = retval) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (((2 * retval ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (retval - retval ))) -> ((Znth ((retval + k_2 )) (l) (0)) = (Znth (((retval - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < retval)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (retval - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((retval - 1 ) - k_3 )) (l) (0))))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (((2 * retval ) + 1 ) < INT_MAX) ” 
  &&  “ (retval = retval) ” 
  &&  “ ((Zlength (l)) = retval) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (((2 * retval ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < 0)) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (retval - t_2 ))) /\ ((Znth ((t_2 + k_4 )) (l) (0)) <> (Znth (((retval - 1 ) - k_4 )) (l) (0))))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_3 := 
forall (str_pre: Z) (l: (@list Z)) (k_3: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_4_1 := 
forall (k_4: Z) (str_pre: Z) (l: (@list Z)) (i: Z) (n: Z) (best: Z) (retval: Z) (k_2: Z) ,
  “ ((retval = 1) -> forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - i ))) -> ((Znth ((i + k_3 )) (l) (0)) = (Znth (((n - 1 ) - k_3 )) (l) (0))))) ” 
  &&  “ ((retval = 0) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (n - i ))) /\ ((Znth ((i + k_4 )) (l) (0)) <> (Znth (((n - 1 ) - k_4 )) (l) (0))))) ” 
  &&  “ (retval = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((Znth (k_5) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((retval = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((retval = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (retval = 1) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((retval = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((retval = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (retval = 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_4_2 := 
forall (k_4: Z) (str_pre: Z) (l: (@list Z)) (i: Z) (n: Z) (best: Z) (retval: Z) (k_2: Z) ,
  “ ((retval = 1) -> forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - i ))) -> ((Znth ((i + k_3 )) (l) (0)) = (Znth (((n - 1 ) - k_3 )) (l) (0))))) ” 
  &&  “ ((retval = 0) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (n - i ))) /\ ((Znth ((i + k_4 )) (l) (0)) <> (Znth (((n - 1 ) - k_4 )) (l) (0))))) ” 
  &&  “ (retval = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((Znth (k_5) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((retval = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((retval = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (retval = 1) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((retval = 1) -> forall (k: Z) , (((0 <= k) /\ (k < (n - i ))) -> ((Znth ((i + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0))))) ” 
  &&  “ ((retval = 0) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) /\ ((Znth ((i + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ” 
  &&  “ (retval = 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_5_1 := 
forall (str_pre: Z) (l: (@list Z)) (k_4: Z) (k_3: Z) (k_6: Z) (i: Z) (n: Z) (best: Z) (ok: Z) ,
  “ (ok = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((ok = 1) -> forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < (n - i ))) -> ((Znth ((i + k_5 )) (l) (0)) = (Znth (((n - 1 ) - k_5 )) (l) (0))))) ” 
  &&  “ ((ok = 0) -> exists (k_6: Z) , (((0 <= k_6) /\ (k_6 < (n - i ))) /\ ((Znth ((i + k_6 )) (l) (0)) <> (Znth (((n - 1 ) - k_6 )) (l) (0))))) ” 
  &&  “ (ok = 1) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) -> ((Znth ((i + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (n - t_2 ))) /\ ((Znth ((t_2 + k_4 )) (l) (0)) <> (Znth (((n - 1 ) - k_4 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - i ))) -> ((Znth ((i + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (n - t_2 ))) /\ ((Znth ((t_2 + k_4 )) (l) (0)) <> (Znth (((n - 1 ) - k_4 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_5_2 := 
forall (str_pre: Z) (l: (@list Z)) (k_4: Z) (k_3: Z) (k_6: Z) (i: Z) (n: Z) (best: Z) (ok: Z) ,
  “ (ok <> 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (best = n) ” 
  &&  “ ((ok = 1) -> forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < (n - i ))) -> ((Znth ((i + k_5 )) (l) (0)) = (Znth (((n - 1 ) - k_5 )) (l) (0))))) ” 
  &&  “ ((ok = 0) -> exists (k_6: Z) , (((0 <= k_6) /\ (k_6 < (n - i ))) /\ ((Znth ((i + k_6 )) (l) (0)) <> (Znth (((n - 1 ) - k_6 )) (l) (0))))) ” 
  &&  “ (ok = 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (n - t_2 ))) /\ ((Znth ((t_2 + k_4 )) (l) (0)) <> (Znth (((n - 1 ) - k_4 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (n - t_2 ))) /\ ((Znth ((t_2 + k_4 )) (l) (0)) <> (Znth (((n - 1 ) - k_4 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_5_3 := 
forall (str_pre: Z) (l: (@list Z)) (k_4: Z) (k_3: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (n - t_2 ))) /\ ((Znth ((t_2 + k_4 )) (l) (0)) <> (Znth (((n - 1 ) - k_4 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> exists (k_4: Z) , (((0 <= k_4) /\ (k_4 < (n - t_2 ))) /\ ((Znth ((t_2 + k_4 )) (l) (0)) <> (Znth (((n - 1 ) - k_4 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_6_1 := 
forall (str_pre: Z) (l: (@list Z)) (k_2: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> exists (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - t ))) /\ ((Znth ((t + k_2 )) (l) (0)) <> (Znth (((n - 1 ) - k_2 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_6_2 := 
forall (str_pre: Z) (l: (@list Z)) (k_3: Z) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (n - best ))) -> ((Znth ((best + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (k_3: Z) , (((0 <= k_3) /\ (k_3 < (n - t ))) /\ ((Znth ((t + k_3 )) (l) (0)) <> (Znth (((n - 1 ) - k_3 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_7 := 
forall (str_pre: Z) (l: (@list Z)) (n: Z) (i: Z) (best: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  (CharArray.undef_full retval ((n + best ) + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ ((n + best ) = (n + best )) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (sublist (0) (0) (l)) )
  **  (CharArray.undef_seg retval 0 ((n + best ) + 1 ) )
.

Definition p010_make_palindrome_entail_wit_8 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_9 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + 0 ) (app (l) ((sublist (0) (0) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + 0 ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_10 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((n + k ) + 1 ) (app ((app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l))))))))) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out ((n + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + (k + 1 ) ) (app (l) ((sublist (0) ((k + 1 )) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + (k + 1 ) ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_11 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) (p_2: Z) ,
  “ (0 <= (n + k )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((n + k ) + 1 ) (app ((app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l))))))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (i: Z) ,
  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (k = best) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < (n - best ))) -> ((Znth ((best + p )) (l) (0)) = (Znth (((n - 1 ) - p )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (p_2: Z) , (((0 <= p_2) /\ (p_2 < (n - t ))) /\ ((Znth ((t + p_2 )) (l) (0)) <> (Znth (((n - 1 ) - p_2 )) (l) (0))))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) (app ((app (l) ((rev ((sublist (0) (best) (l))))))) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_return_wit_1 := 
forall (str_pre: Z) (n: Z) (l: (@list Z)) (suffix2: (@list Z)) (p_2: Z) (n_2: Z) (i: Z) (best: Z) (k_3: Z) (out_len: Z) (out: Z) ,
  “ ((Zlength (l)) = n_2) ” 
  &&  “ (((2 * n_2 ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n_2) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n_2) ” 
  &&  “ (k_3 = best) ” 
  &&  “ (out_len = (n_2 + best )) ” 
  &&  “ (out <> 0) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < (n_2 - best ))) -> ((Znth ((best + p )) (l) (0)) = (Znth (((n_2 - 1 ) - p )) (l) (0)))) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> exists (p_2: Z) , (((0 <= p_2) /\ (p_2 < (n_2 - t ))) /\ ((Znth ((t + p_2 )) (l) (0)) <> (Znth (((n_2 - 1 ) - p_2 )) (l) (0))))) ”
  &&  (CharArray.full str_pre (n_2 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) (app ((app (l) ((rev ((sublist (0) (best) (l))))))) ((cons (0) (nil)))) )
|--
  EX (suffix: (@list Z))  (res: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (res = (app (l) (suffix))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (res)))) -> ((Znth (k) (res) (0)) = (Znth ((((Zlength (res)) - 1 ) - k )) (res) (0)))) ” 
  &&  “ forall (cand: (@list Z)) , ((exists (suffix2: (@list Z)) , (cand = (app (l) (suffix2))) /\ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (cand)))) -> ((Znth (k_2) (cand) (0)) = (Znth ((((Zlength (cand)) - 1 ) - k_2 )) (cand) (0))))) -> ((Zlength (res)) <= (Zlength (cand)))) ”
  &&  (CharArray.full out ((Zlength (res)) + 1 ) (app (res) ((cons (0) (nil)))) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_1_pure := 
forall (n: Z) (l: (@list Z)) (str: Z) (len: Z) ,
  “ (len = n) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p010_make_palindrome_partial_solve_wit_1_aux := 
forall (n: Z) (l: (@list Z)) (str: Z) (len: Z) ,
  “ (len = n) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (len = n) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_1 := p010_make_palindrome_partial_solve_wit_1_pure -> p010_make_palindrome_partial_solve_wit_1_aux.

Definition p010_make_palindrome_partial_solve_wit_2_pure := 
forall (str_pre: Z) (l: (@list Z)) (i: Z) (n: Z) (best: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p010_make_palindrome_partial_solve_wit_2_aux := 
forall (str_pre: Z) (l: (@list Z)) (i: Z) (n: Z) (best: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_2 := p010_make_palindrome_partial_solve_wit_2_pure -> p010_make_palindrome_partial_solve_wit_2_aux.

Definition p010_make_palindrome_partial_solve_wit_3_pure := 
forall (str_pre: Z) (l: (@list Z)) (n: Z) (i: Z) (best: Z) ,
  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + best ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + best ) + 1 ) > 0) ” 
  &&  “ (((n + best ) + 1 ) < INT_MAX) ”
.

Definition p010_make_palindrome_partial_solve_wit_3_aux := 
forall (str_pre: Z) (l: (@list Z)) (n: Z) (i: Z) (best: Z) ,
  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + best ) + 1 ) > 0) ” 
  &&  “ (((n + best ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (i = n) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_3 := p010_make_palindrome_partial_solve_wit_3_pure -> p010_make_palindrome_partial_solve_wit_3_aux.

Definition p010_make_palindrome_partial_solve_wit_4 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (((str_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_5 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
.

Definition p010_make_palindrome_partial_solve_wit_6 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (((str_pre + (((best - 1 ) - k ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre ((best - 1 ) - k ) 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_7 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (((out + ((n + k ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (n + k ) (n + k ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
.

Definition p010_make_palindrome_partial_solve_wit_8 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (0 <= (n + k )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (((2 * n ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (out_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out out_len (n + k ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((sublist (0) (k) ((rev ((sublist (0) (best) (l)))))))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_is_pal_suffix_safety_wit_1 : is_pal_suffix_safety_wit_1.
Axiom proof_of_is_pal_suffix_safety_wit_2 : is_pal_suffix_safety_wit_2.
Axiom proof_of_is_pal_suffix_safety_wit_3 : is_pal_suffix_safety_wit_3.
Axiom proof_of_is_pal_suffix_safety_wit_4 : is_pal_suffix_safety_wit_4.
Axiom proof_of_is_pal_suffix_safety_wit_5 : is_pal_suffix_safety_wit_5.
Axiom proof_of_is_pal_suffix_safety_wit_6 : is_pal_suffix_safety_wit_6.
Axiom proof_of_is_pal_suffix_safety_wit_7 : is_pal_suffix_safety_wit_7.
Axiom proof_of_is_pal_suffix_safety_wit_8 : is_pal_suffix_safety_wit_8.
Axiom proof_of_is_pal_suffix_safety_wit_9 : is_pal_suffix_safety_wit_9.
Axiom proof_of_is_pal_suffix_entail_wit_1 : is_pal_suffix_entail_wit_1.
Axiom proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Axiom proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Axiom proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Axiom proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Axiom proof_of_is_pal_suffix_partial_solve_wit_1 : is_pal_suffix_partial_solve_wit_1.
Axiom proof_of_is_pal_suffix_partial_solve_wit_2 : is_pal_suffix_partial_solve_wit_2.
Axiom proof_of_p010_make_palindrome_safety_wit_1 : p010_make_palindrome_safety_wit_1.
Axiom proof_of_p010_make_palindrome_safety_wit_2 : p010_make_palindrome_safety_wit_2.
Axiom proof_of_p010_make_palindrome_safety_wit_3 : p010_make_palindrome_safety_wit_3.
Axiom proof_of_p010_make_palindrome_safety_wit_4 : p010_make_palindrome_safety_wit_4.
Axiom proof_of_p010_make_palindrome_safety_wit_5 : p010_make_palindrome_safety_wit_5.
Axiom proof_of_p010_make_palindrome_safety_wit_6 : p010_make_palindrome_safety_wit_6.
Axiom proof_of_p010_make_palindrome_safety_wit_7 : p010_make_palindrome_safety_wit_7.
Axiom proof_of_p010_make_palindrome_safety_wit_8 : p010_make_palindrome_safety_wit_8.
Axiom proof_of_p010_make_palindrome_safety_wit_9 : p010_make_palindrome_safety_wit_9.
Axiom proof_of_p010_make_palindrome_safety_wit_10 : p010_make_palindrome_safety_wit_10.
Axiom proof_of_p010_make_palindrome_safety_wit_11 : p010_make_palindrome_safety_wit_11.
Axiom proof_of_p010_make_palindrome_safety_wit_12 : p010_make_palindrome_safety_wit_12.
Axiom proof_of_p010_make_palindrome_safety_wit_13 : p010_make_palindrome_safety_wit_13.
Axiom proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Axiom proof_of_p010_make_palindrome_safety_wit_15 : p010_make_palindrome_safety_wit_15.
Axiom proof_of_p010_make_palindrome_safety_wit_16 : p010_make_palindrome_safety_wit_16.
Axiom proof_of_p010_make_palindrome_safety_wit_17 : p010_make_palindrome_safety_wit_17.
Axiom proof_of_p010_make_palindrome_safety_wit_18 : p010_make_palindrome_safety_wit_18.
Axiom proof_of_p010_make_palindrome_safety_wit_19 : p010_make_palindrome_safety_wit_19.
Axiom proof_of_p010_make_palindrome_safety_wit_20 : p010_make_palindrome_safety_wit_20.
Axiom proof_of_p010_make_palindrome_safety_wit_21 : p010_make_palindrome_safety_wit_21.
Axiom proof_of_p010_make_palindrome_safety_wit_22 : p010_make_palindrome_safety_wit_22.
Axiom proof_of_p010_make_palindrome_safety_wit_23 : p010_make_palindrome_safety_wit_23.
Axiom proof_of_p010_make_palindrome_safety_wit_24 : p010_make_palindrome_safety_wit_24.
Axiom proof_of_p010_make_palindrome_safety_wit_25 : p010_make_palindrome_safety_wit_25.
Axiom proof_of_p010_make_palindrome_safety_wit_26 : p010_make_palindrome_safety_wit_26.
Axiom proof_of_p010_make_palindrome_safety_wit_27 : p010_make_palindrome_safety_wit_27.
Axiom proof_of_p010_make_palindrome_safety_wit_28 : p010_make_palindrome_safety_wit_28.
Axiom proof_of_p010_make_palindrome_safety_wit_29 : p010_make_palindrome_safety_wit_29.
Axiom proof_of_p010_make_palindrome_entail_wit_1 : p010_make_palindrome_entail_wit_1.
Axiom proof_of_p010_make_palindrome_entail_wit_2 : p010_make_palindrome_entail_wit_2.
Axiom proof_of_p010_make_palindrome_entail_wit_3 : p010_make_palindrome_entail_wit_3.
Axiom proof_of_p010_make_palindrome_entail_wit_4_1 : p010_make_palindrome_entail_wit_4_1.
Axiom proof_of_p010_make_palindrome_entail_wit_4_2 : p010_make_palindrome_entail_wit_4_2.
Axiom proof_of_p010_make_palindrome_entail_wit_5_1 : p010_make_palindrome_entail_wit_5_1.
Axiom proof_of_p010_make_palindrome_entail_wit_5_2 : p010_make_palindrome_entail_wit_5_2.
Axiom proof_of_p010_make_palindrome_entail_wit_5_3 : p010_make_palindrome_entail_wit_5_3.
Axiom proof_of_p010_make_palindrome_entail_wit_6_1 : p010_make_palindrome_entail_wit_6_1.
Axiom proof_of_p010_make_palindrome_entail_wit_6_2 : p010_make_palindrome_entail_wit_6_2.
Axiom proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Axiom proof_of_p010_make_palindrome_entail_wit_8 : p010_make_palindrome_entail_wit_8.
Axiom proof_of_p010_make_palindrome_entail_wit_9 : p010_make_palindrome_entail_wit_9.
Axiom proof_of_p010_make_palindrome_entail_wit_10 : p010_make_palindrome_entail_wit_10.
Axiom proof_of_p010_make_palindrome_entail_wit_11 : p010_make_palindrome_entail_wit_11.
Axiom proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_1 : p010_make_palindrome_partial_solve_wit_1.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_2 : p010_make_palindrome_partial_solve_wit_2.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_3_pure : p010_make_palindrome_partial_solve_wit_3_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_3 : p010_make_palindrome_partial_solve_wit_3.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_4 : p010_make_palindrome_partial_solve_wit_4.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_5 : p010_make_palindrome_partial_solve_wit_5.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_6 : p010_make_palindrome_partial_solve_wit_6.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_7 : p010_make_palindrome_partial_solve_wit_7.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_8 : p010_make_palindrome_partial_solve_wit_8.

End VC_Correct.
