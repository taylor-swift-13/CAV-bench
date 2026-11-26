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
Require Import p161_solve.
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

(*----- Function p161_solve -----*)

Definition p161_solve_safety_wit_1 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (retval: Z) ,
  “ (retval = len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ”
  &&  ((( &( "has_letter" ) )) # Int  |->_)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_2 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (retval: Z) ,
  “ (retval = len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition p161_solve_safety_wit_3 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (retval: Z) ,
  “ (retval = len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_4 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (retval: Z) (retval_2: Z) ,
  “ (retval_2 <> 0) ” 
  &&  “ (0 <= (len0 + 1 )) ” 
  &&  “ (retval = len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval_2 (retval + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_5 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p161_solve_safety_wit_6 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p161_solve_safety_wit_7 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_8 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_9 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ False ”
.

Definition p161_solve_safety_wit_10 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p161_solve_safety_wit_11 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_12 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_13 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_14 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_15 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_16 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_17 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> 1)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_18 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (i: Z) (out: Z) (has_letter: Z) ,
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter s_chars )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_19 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (i: Z) (out: Z) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_20 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p161_solve_safety_wit_21 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p161_solve_safety_wit_22 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (((Znth i (app (s_chars) ((cons (0) (nil)))) 0) + 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) + 32 )) ”
.

Definition p161_solve_safety_wit_23 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p161_solve_safety_wit_24 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_25 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p161_solve_safety_wit_26 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ False ”
.

Definition p161_solve_safety_wit_27 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p161_solve_safety_wit_28 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (((Znth i (app (s_chars) ((cons (0) (nil)))) 0) - 32 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) - 32 )) ”
.

Definition p161_solve_safety_wit_29 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p161_solve_safety_wit_30 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars) ((cons (((Znth i (app (s_chars) ((cons (0) (nil)))) 0) + 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_31 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars) ((cons (((Znth i (app (s_chars) ((cons (0) (nil)))) 0) - 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_32 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars) ((cons ((signed_last_nbits ((Znth i (app (s_chars) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_33 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars) ((cons ((Znth i (app (s_chars) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_34 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars) ((cons ((signed_last_nbits ((Znth i (app (s_chars) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_35 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (i: Z) (out: Z) ,
  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_safety_wit_36 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (((len0 - 1 ) - i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len0 - 1 ) - i )) ”
.

Definition p161_solve_safety_wit_37 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ ((len0 - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len0 - 1 )) ”
.

Definition p161_solve_safety_wit_38 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p161_solve_safety_wit_39 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars) ((cons ((Znth ((len0 - 1 ) - i ) (app (s_chars) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p161_solve_safety_wit_40 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out_chars: (@list Z)) (out: Z) ,
  “ (P161SolveOutput s_chars out_chars ) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "n" ) )) # Int  |-> len0)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars )
  **  (CharArray.undef_seg out len0 (len0 + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p161_solve_entail_wit_1 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (retval_2: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len0 + 1 )) ” 
  &&  “ (retval_2 = len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len0)) -> ((Znth (k_2) (s_chars) (0)) <> 0)) ”
  &&  (CharArray.undef_full retval (retval_2 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval_2)
|--
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (retval <> 0) ” 
  &&  “ ((0 = 1) -> (HasEnglishLetter (sublist (0) (0) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (0 = 1))) ”
  &&  ((( &( "n" ) )) # Int  |-> len0)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full retval (len0 + 1 ) )
.

Definition p161_solve_entail_wit_2_1 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((1 = 1) -> (HasEnglishLetter (sublist (0) ((i + 1 )) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (1 = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_entail_wit_2_2 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((1 = 1) -> (HasEnglishLetter (sublist (0) ((i + 1 )) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (1 = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_entail_wit_2_3 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) ((i + 1 )) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_entail_wit_2_4 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) ((i + 1 )) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_entail_wit_2_5 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) ((i + 1 )) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_entail_wit_3 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ (i >= len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < i)) -> ((EnglishLetter (Znth (k_2) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter s_chars )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_entail_wit_4 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (i: Z) (out: Z) (has_letter: Z) ,
  “ (has_letter = 1) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter s_chars )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_entail_wit_5 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (i: Z) (out: Z) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  EX (has_letter: Z)  (out_chars: (@list Z)) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((Zlength (out_chars)) = 0) ” 
  &&  “ (SwapCaseString (sublist (0) (0) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out 0 out_chars )
  **  (CharArray.undef_seg out 0 (len0 + 1 ) )
.

Definition p161_solve_entail_wit_6_1 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars_2: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars_2)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars_2) ((cons ((signed_last_nbits ((Znth i (app (s_chars) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ ((Zlength (out_chars)) = (i + 1 )) ” 
  &&  “ (SwapCaseString (sublist (0) ((i + 1 )) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_chars )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
.

Definition p161_solve_entail_wit_6_2 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars_2: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars_2)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars_2) ((cons ((Znth i (app (s_chars) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ ((Zlength (out_chars)) = (i + 1 )) ” 
  &&  “ (SwapCaseString (sublist (0) ((i + 1 )) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_chars )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
.

Definition p161_solve_entail_wit_6_3 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars_2: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars_2)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars_2) ((cons ((signed_last_nbits ((Znth i (app (s_chars) ((cons (0) (nil)))) 0)) (8))) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ ((Zlength (out_chars)) = (i + 1 )) ” 
  &&  “ (SwapCaseString (sublist (0) ((i + 1 )) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_chars )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
.

Definition p161_solve_entail_wit_6_4 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars_2: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars_2)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars_2) ((cons (((Znth i (app (s_chars) ((cons (0) (nil)))) 0) - 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ ((Zlength (out_chars)) = (i + 1 )) ” 
  &&  “ (SwapCaseString (sublist (0) ((i + 1 )) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_chars )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
.

Definition p161_solve_entail_wit_6_5 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars_2: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars_2)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars_2) ((cons (((Znth i (app (s_chars) ((cons (0) (nil)))) 0) + 32 )) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ ((Zlength (out_chars)) = (i + 1 )) ” 
  &&  “ (SwapCaseString (sublist (0) ((i + 1 )) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_chars )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
.

Definition p161_solve_entail_wit_7 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars_2: (@list Z)) (i: Z) ,
  “ (i >= len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars_2)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars_2 )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  EX (out_chars: (@list Z)) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (SwapCaseString s_chars out_chars ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars )
  **  (CharArray.undef_seg out len0 (len0 + 1 ) )
.

Definition p161_solve_entail_wit_8 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (i: Z) (out: Z) (has_letter: Z) ,
  “ (has_letter <> 1) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter s_chars )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_entail_wit_9 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (i: Z) (out: Z) ,
  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (i = len0) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  EX (has_letter: Z)  (out_chars: (@list Z)) ,
  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((Zlength (out_chars)) = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 0)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out 0 out_chars )
  **  (CharArray.undef_seg out 0 (len0 + 1 ) )
.

Definition p161_solve_entail_wit_10 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars_2: (@list Z)) (i: Z) ,
  “ (0 <= (len0 + 1 )) ” 
  &&  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars_2) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  (CharArray.full out (i + 1 ) (app (out_chars_2) ((cons ((Znth ((len0 - 1 ) - i ) (app (s_chars) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len0) ” 
  &&  “ ((Zlength (out_chars)) = (i + 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i + 1 ))) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) out_chars )
  **  (CharArray.undef_seg out (i + 1 ) (len0 + 1 ) )
.

Definition p161_solve_entail_wit_11 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars_2: (@list Z)) (i: Z) ,
  “ (i >= len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars_2)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars_2) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars_2 )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  EX (out_chars: (@list Z)) ,
  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (ReverseString s_chars out_chars ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars )
  **  (CharArray.undef_seg out len0 (len0 + 1 ) )
.

Definition p161_solve_entail_wit_12_1 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out_chars_2: (@list Z)) (out: Z) ,
  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (SwapCaseString s_chars out_chars_2 ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars_2 )
  **  (CharArray.undef_seg out len0 (len0 + 1 ) )
|--
  EX (out_chars: (@list Z)) ,
  “ (P161SolveOutput s_chars out_chars ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars )
  **  (CharArray.undef_seg out len0 (len0 + 1 ) )
.

Definition p161_solve_entail_wit_12_2 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out_chars_2: (@list Z)) (out: Z) ,
  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (ReverseString s_chars out_chars_2 ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars_2 )
  **  (CharArray.undef_seg out len0 (len0 + 1 ) )
|--
  EX (out_chars: (@list Z)) ,
  “ (P161SolveOutput s_chars out_chars ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars )
  **  (CharArray.undef_seg out len0 (len0 + 1 ) )
.

Definition p161_solve_entail_wit_13 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out_chars_2: (@list Z)) (out: Z) ,
  “ (0 <= len0) ” 
  &&  “ (0 <= (len0 + 1 )) ” 
  &&  “ (P161SolveOutput s_chars out_chars_2 ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (len0 + 1 ) (app (out_chars_2) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (len0 + 1 ) (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  EX (has_letter: Z)  (i: Z)  (out_chars: (@list Z)) ,
  “ (P161SolveOutput s_chars out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "has_letter" ) )) # Int  |-> has_letter)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (len0 + 1 ) (app (out_chars) ((cons (0) (nil)))) )
.

Definition p161_solve_return_wit_1 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out_chars_2: (@list Z)) (out: Z) (i: Z) (has_letter: Z) ,
  “ (P161SolveOutput s_chars out_chars_2 ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (i = len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out (len0 + 1 ) (app (out_chars_2) ((cons (0) (nil)))) )
|--
  EX (out_chars: (@list Z)) ,
  “ (P161SolveOutput s_chars out_chars ) ”
  &&  (CharArray.full out ((Zlength (out_chars)) + 1 ) (app (out_chars) ((cons (0) (nil)))) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
.

Definition p161_solve_partial_solve_wit_1_pure := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) ,
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len0)) -> ((Znth (k_2) (s_chars) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ”
.

Definition p161_solve_partial_solve_wit_1_aux := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) ,
  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len0)) -> ((Znth (k_2) (s_chars) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len0)) -> ((Znth (k_2) (s_chars) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
.

Definition p161_solve_partial_solve_wit_1 := p161_solve_partial_solve_wit_1_pure -> p161_solve_partial_solve_wit_1_aux.

Definition p161_solve_partial_solve_wit_2_pure := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (retval: Z) ,
  “ (retval = len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "has_letter" ) )) # Int  |-> 0)
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ”
.

Definition p161_solve_partial_solve_wit_2_aux := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (retval: Z) ,
  “ (retval = len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
|--
  “ ((retval + 1 ) > 0) ” 
  &&  “ ((retval + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (len0 + 1 )) ” 
  &&  “ (retval = len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ ((Zlength (s_chars)) = len0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len0)) -> ((Znth (k) (s_chars) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
.

Definition p161_solve_partial_solve_wit_2 := p161_solve_partial_solve_wit_2_pure -> p161_solve_partial_solve_wit_2_aux.

Definition p161_solve_partial_solve_wit_3 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out: Z) (has_letter: Z) (i: Z) ,
  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
|--
  “ (i < len0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ (0 <= has_letter) ” 
  &&  “ (has_letter <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((has_letter = 1) -> (HasEnglishLetter (sublist (0) (i) (s_chars)) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((EnglishLetter (Znth (k) (s_chars) (0)) ) -> (has_letter = 1))) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (len0 + 1 ) )
.

Definition p161_solve_partial_solve_wit_4 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (((s_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (s_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre i 0 (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
.

Definition p161_solve_partial_solve_wit_5 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
.

Definition p161_solve_partial_solve_wit_6 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
.

Definition p161_solve_partial_solve_wit_7 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
.

Definition p161_solve_partial_solve_wit_8 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
.

Definition p161_solve_partial_solve_wit_9 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (0 <= (len0 + 1 )) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth i (app (s_chars) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (i < len0) ” 
  &&  “ (HasEnglishLetter s_chars ) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ (SwapCaseString (sublist (0) (i) (s_chars)) out_chars ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 1) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
.

Definition p161_solve_partial_solve_wit_10 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  (((s_pre + (((len0 - 1 ) - i ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((len0 - 1 ) - i ) (app (s_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s_pre ((len0 - 1 ) - i ) 0 (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
.

Definition p161_solve_partial_solve_wit_11 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (has_letter: Z) (out: Z) (out_chars: (@list Z)) (i: Z) ,
  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
  **  (CharArray.undef_seg out i (len0 + 1 ) )
|--
  “ (0 <= (len0 + 1 )) ” 
  &&  “ (i < len0) ” 
  &&  “ ((HasEnglishLetter s_chars ) -> (0 = 1)) ” 
  &&  “ (0 <= len0) ” 
  &&  “ ((len0 + 1 ) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len0) ” 
  &&  “ ((Zlength (out_chars)) = i) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < i)) -> ((Znth (k) (out_chars) (0)) = (Znth (((len0 - 1 ) - k )) (s_chars) (0)))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (has_letter = 0) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out i out_chars )
.

Definition p161_solve_partial_solve_wit_12 := 
forall (s_pre: Z) (len0: Z) (s_chars: (@list Z)) (out_chars: (@list Z)) (out: Z) ,
  “ (P161SolveOutput s_chars out_chars ) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars )
  **  (CharArray.undef_seg out len0 (len0 + 1 ) )
|--
  “ (0 <= len0) ” 
  &&  “ (0 <= (len0 + 1 )) ” 
  &&  “ (P161SolveOutput s_chars out_chars ) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (len0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out len0 len0 (len0 + 1 ) )
  **  (CharArray.full s_pre (len0 + 1 ) (app (s_chars) ((cons (0) (nil)))) )
  **  (CharArray.full out len0 out_chars )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p161_solve_safety_wit_1 : p161_solve_safety_wit_1.
Axiom proof_of_p161_solve_safety_wit_2 : p161_solve_safety_wit_2.
Axiom proof_of_p161_solve_safety_wit_3 : p161_solve_safety_wit_3.
Axiom proof_of_p161_solve_safety_wit_4 : p161_solve_safety_wit_4.
Axiom proof_of_p161_solve_safety_wit_5 : p161_solve_safety_wit_5.
Axiom proof_of_p161_solve_safety_wit_6 : p161_solve_safety_wit_6.
Axiom proof_of_p161_solve_safety_wit_7 : p161_solve_safety_wit_7.
Axiom proof_of_p161_solve_safety_wit_8 : p161_solve_safety_wit_8.
Axiom proof_of_p161_solve_safety_wit_9 : p161_solve_safety_wit_9.
Axiom proof_of_p161_solve_safety_wit_10 : p161_solve_safety_wit_10.
Axiom proof_of_p161_solve_safety_wit_11 : p161_solve_safety_wit_11.
Axiom proof_of_p161_solve_safety_wit_12 : p161_solve_safety_wit_12.
Axiom proof_of_p161_solve_safety_wit_13 : p161_solve_safety_wit_13.
Axiom proof_of_p161_solve_safety_wit_14 : p161_solve_safety_wit_14.
Axiom proof_of_p161_solve_safety_wit_15 : p161_solve_safety_wit_15.
Axiom proof_of_p161_solve_safety_wit_16 : p161_solve_safety_wit_16.
Axiom proof_of_p161_solve_safety_wit_17 : p161_solve_safety_wit_17.
Axiom proof_of_p161_solve_safety_wit_18 : p161_solve_safety_wit_18.
Axiom proof_of_p161_solve_safety_wit_19 : p161_solve_safety_wit_19.
Axiom proof_of_p161_solve_safety_wit_20 : p161_solve_safety_wit_20.
Axiom proof_of_p161_solve_safety_wit_21 : p161_solve_safety_wit_21.
Axiom proof_of_p161_solve_safety_wit_22 : p161_solve_safety_wit_22.
Axiom proof_of_p161_solve_safety_wit_23 : p161_solve_safety_wit_23.
Axiom proof_of_p161_solve_safety_wit_24 : p161_solve_safety_wit_24.
Axiom proof_of_p161_solve_safety_wit_25 : p161_solve_safety_wit_25.
Axiom proof_of_p161_solve_safety_wit_26 : p161_solve_safety_wit_26.
Axiom proof_of_p161_solve_safety_wit_27 : p161_solve_safety_wit_27.
Axiom proof_of_p161_solve_safety_wit_28 : p161_solve_safety_wit_28.
Axiom proof_of_p161_solve_safety_wit_29 : p161_solve_safety_wit_29.
Axiom proof_of_p161_solve_safety_wit_30 : p161_solve_safety_wit_30.
Axiom proof_of_p161_solve_safety_wit_31 : p161_solve_safety_wit_31.
Axiom proof_of_p161_solve_safety_wit_32 : p161_solve_safety_wit_32.
Axiom proof_of_p161_solve_safety_wit_33 : p161_solve_safety_wit_33.
Axiom proof_of_p161_solve_safety_wit_34 : p161_solve_safety_wit_34.
Axiom proof_of_p161_solve_safety_wit_35 : p161_solve_safety_wit_35.
Axiom proof_of_p161_solve_safety_wit_36 : p161_solve_safety_wit_36.
Axiom proof_of_p161_solve_safety_wit_37 : p161_solve_safety_wit_37.
Axiom proof_of_p161_solve_safety_wit_38 : p161_solve_safety_wit_38.
Axiom proof_of_p161_solve_safety_wit_39 : p161_solve_safety_wit_39.
Axiom proof_of_p161_solve_safety_wit_40 : p161_solve_safety_wit_40.
Axiom proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Axiom proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Axiom proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Axiom proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Axiom proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Axiom proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Axiom proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Axiom proof_of_p161_solve_entail_wit_4 : p161_solve_entail_wit_4.
Axiom proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Axiom proof_of_p161_solve_entail_wit_6_1 : p161_solve_entail_wit_6_1.
Axiom proof_of_p161_solve_entail_wit_6_2 : p161_solve_entail_wit_6_2.
Axiom proof_of_p161_solve_entail_wit_6_3 : p161_solve_entail_wit_6_3.
Axiom proof_of_p161_solve_entail_wit_6_4 : p161_solve_entail_wit_6_4.
Axiom proof_of_p161_solve_entail_wit_6_5 : p161_solve_entail_wit_6_5.
Axiom proof_of_p161_solve_entail_wit_7 : p161_solve_entail_wit_7.
Axiom proof_of_p161_solve_entail_wit_8 : p161_solve_entail_wit_8.
Axiom proof_of_p161_solve_entail_wit_9 : p161_solve_entail_wit_9.
Axiom proof_of_p161_solve_entail_wit_10 : p161_solve_entail_wit_10.
Axiom proof_of_p161_solve_entail_wit_11 : p161_solve_entail_wit_11.
Axiom proof_of_p161_solve_entail_wit_12_1 : p161_solve_entail_wit_12_1.
Axiom proof_of_p161_solve_entail_wit_12_2 : p161_solve_entail_wit_12_2.
Axiom proof_of_p161_solve_entail_wit_13 : p161_solve_entail_wit_13.
Axiom proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Axiom proof_of_p161_solve_partial_solve_wit_1_pure : p161_solve_partial_solve_wit_1_pure.
Axiom proof_of_p161_solve_partial_solve_wit_1 : p161_solve_partial_solve_wit_1.
Axiom proof_of_p161_solve_partial_solve_wit_2_pure : p161_solve_partial_solve_wit_2_pure.
Axiom proof_of_p161_solve_partial_solve_wit_2 : p161_solve_partial_solve_wit_2.
Axiom proof_of_p161_solve_partial_solve_wit_3 : p161_solve_partial_solve_wit_3.
Axiom proof_of_p161_solve_partial_solve_wit_4 : p161_solve_partial_solve_wit_4.
Axiom proof_of_p161_solve_partial_solve_wit_5 : p161_solve_partial_solve_wit_5.
Axiom proof_of_p161_solve_partial_solve_wit_6 : p161_solve_partial_solve_wit_6.
Axiom proof_of_p161_solve_partial_solve_wit_7 : p161_solve_partial_solve_wit_7.
Axiom proof_of_p161_solve_partial_solve_wit_8 : p161_solve_partial_solve_wit_8.
Axiom proof_of_p161_solve_partial_solve_wit_9 : p161_solve_partial_solve_wit_9.
Axiom proof_of_p161_solve_partial_solve_wit_10 : p161_solve_partial_solve_wit_10.
Axiom proof_of_p161_solve_partial_solve_wit_11 : p161_solve_partial_solve_wit_11.
Axiom proof_of_p161_solve_partial_solve_wit_12 : p161_solve_partial_solve_wit_12.

End VC_Correct.
