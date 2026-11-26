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
Require Import p061_correct_bracketing.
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

(*----- Function p061_correct_bracketing -----*)

Definition p061_correct_bracketing_safety_wit_1 := 
forall (brackets_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> (((Znth (k) (l) (0)) = 40) \/ ((Znth (k) (l) (0)) = 41))) ”
  &&  ((( &( "level" ) )) # Int  |->_)
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_2 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (n: Z) ,
  “ (level = 0) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_3 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p061_correct_bracketing_safety_wit_4 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_5 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p061_correct_bracketing_safety_wit_6 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (41 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 41) ”
.

Definition p061_correct_bracketing_safety_wit_7 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_8 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p061_correct_bracketing_safety_wit_9 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_10 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_11 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_12 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ (level < 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ False ”
.

Definition p061_correct_bracketing_safety_wit_13 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((level + 1 ) < 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
|--
  “ False ”
.

Definition p061_correct_bracketing_safety_wit_14 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((level - 1 ) < 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_15 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((level + 1 ) >= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_16 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((level - 1 ) >= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_17 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ (level >= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_18 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ (i >= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_19 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ (level <> 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_20 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ (level = 0) ” 
  &&  “ (i >= n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p061_correct_bracketing_entail_wit_1 := 
forall (brackets_pre: Z) (n: Z) (l: (@list Z)) ,
  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> (((Znth (k_2) (l) (0)) = 40) \/ ((Znth (k_2) (l) (0)) = 41))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 = 0) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full brackets_pre ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p061_correct_bracketing_entail_wit_2 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (retval: Z) ,
  “ (retval = (Zlength (l))) ” 
  &&  “ (level = 0) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full brackets_pre ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (level = 0) ” 
  &&  “ (retval = (Zlength (l))) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full brackets_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p061_correct_bracketing_entail_wit_3 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (n: Z) ,
  “ (level = 0) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (level <= 0) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (0) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= 0)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p061_correct_bracketing_entail_wit_4_1 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ (level >= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (level <= (i + 1 )) ” 
  &&  “ (level = (bracket_balance ((sublist (0) ((i + 1 )) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= (i + 1 ))) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p061_correct_bracketing_entail_wit_4_2 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((level - 1 ) >= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level - 1 ) <= (i + 1 )) ” 
  &&  “ ((level - 1 ) = (bracket_balance ((sublist (0) ((i + 1 )) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= (i + 1 ))) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p061_correct_bracketing_entail_wit_4_3 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((level + 1 ) >= 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ ((level + 1 ) <= (i + 1 )) ” 
  &&  “ ((level + 1 ) = (bracket_balance ((sublist (0) ((i + 1 )) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= (i + 1 ))) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p061_correct_bracketing_return_wit_1 := 
forall (brackets_pre: Z) (n: Z) (l: (@list Z)) (level: Z) (i: Z) (n_2: Z) ,
  “ (level = 0) ” 
  &&  “ (i >= n_2) ” 
  &&  “ (n_2 = (Zlength (l))) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_2) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n_2 + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (1 = 0) ” 
  &&  “ ~((correct_bracketing l )) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (1 = 1) ” 
  &&  “ (correct_bracketing l ) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p061_correct_bracketing_return_wit_2 := 
forall (brackets_pre: Z) (n: Z) (l: (@list Z)) (level: Z) (i: Z) (n_2: Z) ,
  “ (level <> 0) ” 
  &&  “ (i >= n_2) ” 
  &&  “ (n_2 = (Zlength (l))) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_2) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n_2 + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 = 0) ” 
  &&  “ ~((correct_bracketing l )) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 = 1) ” 
  &&  “ (correct_bracketing l ) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p061_correct_bracketing_return_wit_3 := 
forall (brackets_pre: Z) (n: Z) (l: (@list Z)) (level: Z) (i: Z) (n_2: Z) ,
  “ ((level - 1 ) < 0) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 41) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n_2) ” 
  &&  “ (n_2 = (Zlength (l))) ” 
  &&  “ (n_2 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_2) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n_2 + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 = 0) ” 
  &&  “ ~((correct_bracketing l )) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 = 1) ” 
  &&  “ (correct_bracketing l ) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p061_correct_bracketing_partial_solve_wit_1_pure := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) ,
  “ (level = 0) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (CharArray.full brackets_pre ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = (Zlength (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p061_correct_bracketing_partial_solve_wit_1_aux := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) ,
  “ (level = 0) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full brackets_pre ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ ((Zlength (l)) = (Zlength (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (l)))) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (level = 0) ” 
  &&  “ (0 <= (Zlength (l))) ” 
  &&  “ ((Zlength (l)) < INT_MAX) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (l)))) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full brackets_pre ((Zlength (l)) + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p061_correct_bracketing_partial_solve_wit_1 := p061_correct_bracketing_partial_solve_wit_1_pure -> p061_correct_bracketing_partial_solve_wit_1_aux.

Definition p061_correct_bracketing_partial_solve_wit_2 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (((brackets_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i brackets_pre i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p061_correct_bracketing_partial_solve_wit_3 := 
forall (brackets_pre: Z) (l: (@list Z)) (level: Z) (i: Z) (n: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (CharArray.full brackets_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 40) ” 
  &&  “ (i < n) ” 
  &&  “ (n = (Zlength (l))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (bracket_balance ((sublist (0) (i) (l))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j <= i)) -> (0 <= (bracket_balance ((sublist (0) (j) (l)))))) ”
  &&  (((brackets_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i brackets_pre i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p061_correct_bracketing_safety_wit_1 : p061_correct_bracketing_safety_wit_1.
Axiom proof_of_p061_correct_bracketing_safety_wit_2 : p061_correct_bracketing_safety_wit_2.
Axiom proof_of_p061_correct_bracketing_safety_wit_3 : p061_correct_bracketing_safety_wit_3.
Axiom proof_of_p061_correct_bracketing_safety_wit_4 : p061_correct_bracketing_safety_wit_4.
Axiom proof_of_p061_correct_bracketing_safety_wit_5 : p061_correct_bracketing_safety_wit_5.
Axiom proof_of_p061_correct_bracketing_safety_wit_6 : p061_correct_bracketing_safety_wit_6.
Axiom proof_of_p061_correct_bracketing_safety_wit_7 : p061_correct_bracketing_safety_wit_7.
Axiom proof_of_p061_correct_bracketing_safety_wit_8 : p061_correct_bracketing_safety_wit_8.
Axiom proof_of_p061_correct_bracketing_safety_wit_9 : p061_correct_bracketing_safety_wit_9.
Axiom proof_of_p061_correct_bracketing_safety_wit_10 : p061_correct_bracketing_safety_wit_10.
Axiom proof_of_p061_correct_bracketing_safety_wit_11 : p061_correct_bracketing_safety_wit_11.
Axiom proof_of_p061_correct_bracketing_safety_wit_12 : p061_correct_bracketing_safety_wit_12.
Axiom proof_of_p061_correct_bracketing_safety_wit_13 : p061_correct_bracketing_safety_wit_13.
Axiom proof_of_p061_correct_bracketing_safety_wit_14 : p061_correct_bracketing_safety_wit_14.
Axiom proof_of_p061_correct_bracketing_safety_wit_15 : p061_correct_bracketing_safety_wit_15.
Axiom proof_of_p061_correct_bracketing_safety_wit_16 : p061_correct_bracketing_safety_wit_16.
Axiom proof_of_p061_correct_bracketing_safety_wit_17 : p061_correct_bracketing_safety_wit_17.
Axiom proof_of_p061_correct_bracketing_safety_wit_18 : p061_correct_bracketing_safety_wit_18.
Axiom proof_of_p061_correct_bracketing_safety_wit_19 : p061_correct_bracketing_safety_wit_19.
Axiom proof_of_p061_correct_bracketing_safety_wit_20 : p061_correct_bracketing_safety_wit_20.
Axiom proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Axiom proof_of_p061_correct_bracketing_entail_wit_2 : p061_correct_bracketing_entail_wit_2.
Axiom proof_of_p061_correct_bracketing_entail_wit_3 : p061_correct_bracketing_entail_wit_3.
Axiom proof_of_p061_correct_bracketing_entail_wit_4_1 : p061_correct_bracketing_entail_wit_4_1.
Axiom proof_of_p061_correct_bracketing_entail_wit_4_2 : p061_correct_bracketing_entail_wit_4_2.
Axiom proof_of_p061_correct_bracketing_entail_wit_4_3 : p061_correct_bracketing_entail_wit_4_3.
Axiom proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Axiom proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Axiom proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Axiom proof_of_p061_correct_bracketing_partial_solve_wit_1_pure : p061_correct_bracketing_partial_solve_wit_1_pure.
Axiom proof_of_p061_correct_bracketing_partial_solve_wit_1 : p061_correct_bracketing_partial_solve_wit_1.
Axiom proof_of_p061_correct_bracketing_partial_solve_wit_2 : p061_correct_bracketing_partial_solve_wit_2.
Axiom proof_of_p061_correct_bracketing_partial_solve_wit_3 : p061_correct_bracketing_partial_solve_wit_3.

End VC_Correct.
