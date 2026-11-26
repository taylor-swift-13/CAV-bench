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
Require Import p141_file_name_check.
Require Import string_bridge.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p141_file_name_check -----*)

Definition p141_file_name_check_safety_wit_1 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "numdigit" ) )) # Int  |->_)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_2 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "numdot" ) )) # Int  |->_)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_3 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_4 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "alpha" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_5 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "suffix" ) )) # Int  |->_)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_6 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p141_file_name_check_safety_wit_7 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval < 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_8 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "w" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_9 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p141_file_name_check_safety_wit_10 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p141_file_name_check_safety_wit_11 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_12 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p141_file_name_check_safety_wit_13 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p141_file_name_check_safety_wit_14 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_15 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_16 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_17 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_18 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_19 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_20 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_21 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_22 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_23 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c0" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ ((retval - 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 4 )) ”
.

Definition p141_file_name_check_safety_wit_24 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c0" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p141_file_name_check_safety_wit_25 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c0" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ ((retval - 4 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 4 )) ”
.

Definition p141_file_name_check_safety_wit_26 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c0" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p141_file_name_check_safety_wit_27 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c1" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ ((retval - 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 3 )) ”
.

Definition p141_file_name_check_safety_wit_28 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c1" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p141_file_name_check_safety_wit_29 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c1" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ ((retval - 3 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 3 )) ”
.

Definition p141_file_name_check_safety_wit_30 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c1" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p141_file_name_check_safety_wit_31 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c2" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ ((retval - 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 2 )) ”
.

Definition p141_file_name_check_safety_wit_32 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c2" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p141_file_name_check_safety_wit_33 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c2" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ ((retval - 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 2 )) ”
.

Definition p141_file_name_check_safety_wit_34 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c2" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p141_file_name_check_safety_wit_35 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c3" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition p141_file_name_check_safety_wit_36 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c3" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_37 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c3" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition p141_file_name_check_safety_wit_38 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "c3" ) )) # Int  |->_)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_39 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p141_file_name_check_safety_wit_40 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p141_file_name_check_safety_wit_41 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (116 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 116) ”
.

Definition p141_file_name_check_safety_wit_42 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (116 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 116) ”
.

Definition p141_file_name_check_safety_wit_43 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p141_file_name_check_safety_wit_44 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p141_file_name_check_safety_wit_45 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (116 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 116) ”
.

Definition p141_file_name_check_safety_wit_46 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (116 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 116) ”
.

Definition p141_file_name_check_safety_wit_47 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_48 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_49 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_50 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_51 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_52 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_53 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_54 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_55 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_56 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_57 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_58 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_59 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_60 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_61 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_62 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_63 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p141_file_name_check_safety_wit_64 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (120 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 120) ”
.

Definition p141_file_name_check_safety_wit_65 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_66 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (101 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 101) ”
.

Definition p141_file_name_check_safety_wit_67 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_68 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_69 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_70 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_71 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_72 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_73 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_74 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_75 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_76 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_77 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_78 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_79 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_80 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_81 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_82 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p141_file_name_check_safety_wit_83 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_84 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_85 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_86 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_87 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_88 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_89 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_90 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_91 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_92 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_93 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_94 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_95 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (108 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 108) ”
.

Definition p141_file_name_check_safety_wit_96 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (108 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 108) ”
.

Definition p141_file_name_check_safety_wit_97 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (108 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 108) ”
.

Definition p141_file_name_check_safety_wit_98 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (108 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 108) ”
.

Definition p141_file_name_check_safety_wit_99 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_100 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_101 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_102 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_103 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_104 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_105 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_106 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_107 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_108 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_109 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_110 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_111 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_112 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_113 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_114 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_115 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_116 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_117 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_118 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_119 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_120 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_121 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_122 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 1)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_123 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_124 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_125 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_126 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_127 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_128 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_129 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_130 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_131 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_132 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_133 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_134 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_135 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_136 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_137 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_138 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "c3" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c2" ) )) # Int  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c1" ) )) # Int  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "c0" ) )) # Int  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "w" ) )) # Int  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 1)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_139 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p141_file_name_check_safety_wit_140 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (57 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 57) ”
.

Definition p141_file_name_check_safety_wit_141 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ ((numdigit + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numdigit + 1 )) ”
.

Definition p141_file_name_check_safety_wit_142 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_143 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p141_file_name_check_safety_wit_144 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p141_file_name_check_safety_wit_145 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> (numdigit + 1 ))
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (46 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 46) ”
.

Definition p141_file_name_check_safety_wit_146 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_147 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> (numdigit + 1 ))
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ False ”
.

Definition p141_file_name_check_safety_wit_148 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ ((numdot + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numdot + 1 )) ”
.

Definition p141_file_name_check_safety_wit_149 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_150 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> (numdigit + 1 ))
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p141_file_name_check_safety_wit_151 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> (numdigit + 1 ))
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_152 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p141_file_name_check_safety_wit_153 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_154 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p141_file_name_check_safety_wit_155 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_156 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> (numdot + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p141_file_name_check_safety_wit_157 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> (numdot + 1 ))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_158 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p141_file_name_check_safety_wit_159 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (numdigit > 3) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_160 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (numdigit <= 3) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_safety_wit_161 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (numdot <> 1) ” 
  &&  “ (numdigit <= 3) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p141_file_name_check_safety_wit_162 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (numdot = 1) ” 
  &&  “ (numdigit <= 3) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  ((( &( "w" ) )) # Int  |-> w)
  **  ((( &( "c0" ) )) # Int  |-> c0)
  **  ((( &( "c1" ) )) # Int  |-> c1)
  **  ((( &( "c2" ) )) # Int  |-> c2)
  **  ((( &( "c3" ) )) # Int  |-> c3)
  **  ((( &( "alpha" ) )) # Int  |-> alpha)
  **  ((( &( "suffix" ) )) # Int  |-> suffix)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numdigit" ) )) # Int  |-> numdigit)
  **  ((( &( "numdot" ) )) # Int  |-> numdot)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p141_file_name_check_entail_wit_1_1 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) = (Znth (0) (l) (0))) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (digit_count_upto (0) (l))) ” 
  &&  “ (0 = (dot_count_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_1_2 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) = (Znth (0) (l) (0))) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (digit_count_upto (0) (l))) ” 
  &&  “ (0 = (dot_count_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_1_3 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) = (Znth (0) (l) (0))) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (digit_count_upto (0) (l))) ” 
  &&  “ (0 = (dot_count_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_1_4 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) = (Znth (0) (l) (0))) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (digit_count_upto (0) (l))) ” 
  &&  “ (0 = (dot_count_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_1_5 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) = (Znth (0) (l) (0))) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (digit_count_upto (0) (l))) ” 
  &&  “ (0 = (dot_count_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_1_6 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) = (Znth (0) (l) (0))) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (1 = 1) ” 
  &&  “ (1 = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (digit_count_upto (0) (l))) ” 
  &&  “ (0 = (dot_count_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_2_1 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= (i + 1 )) ” 
  &&  “ (0 <= (numdot + 1 )) ” 
  &&  “ ((numdot + 1 ) <= (i + 1 )) ” 
  &&  “ (numdigit = (digit_count_upto ((i + 1 )) (l))) ” 
  &&  “ ((numdot + 1 ) = (dot_count_upto ((i + 1 )) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_2_2 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= (i + 1 )) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= (i + 1 )) ” 
  &&  “ (numdigit = (digit_count_upto ((i + 1 )) (l))) ” 
  &&  “ (numdot = (dot_count_upto ((i + 1 )) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_2_3 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= (i + 1 )) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= (i + 1 )) ” 
  &&  “ (numdigit = (digit_count_upto ((i + 1 )) (l))) ” 
  &&  “ (numdot = (dot_count_upto ((i + 1 )) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_entail_wit_2_4 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (numdigit + 1 )) ” 
  &&  “ ((numdigit + 1 ) <= (i + 1 )) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= (i + 1 )) ” 
  &&  “ ((numdigit + 1 ) = (digit_count_upto ((i + 1 )) (l))) ” 
  &&  “ (numdot = (dot_count_upto ((i + 1 )) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_1 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (numdot = 1) ” 
  &&  “ (numdigit <= 3) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 1 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_2 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (numdot <> 1) ” 
  &&  “ (numdigit <= 3) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_3 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (numdigit > 3) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_4 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_5 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) <> 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_6 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_7 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_8 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_9 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_10 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_11 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_12 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_13 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_14 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_15 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 120) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_16 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_17 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_18 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_19 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0) <> 108) ” 
  &&  “ ((Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0) = 108) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) = 100) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 101) ” 
  &&  “ ((Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0) <> 116) ” 
  &&  “ ((Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0) = 46) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_20 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) < 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_21 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) < 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_22 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_return_wit_23 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval < 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_141_spec l 0 ) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_1_pure := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "suffix" ) )) # Int  |-> 0)
  **  ((( &( "alpha" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "numdot" ) )) # Int  |-> 0)
  **  ((( &( "numdigit" ) )) # Int  |-> 0)
  **  ((( &( "file_name" ) )) # Ptr  |-> file_name_pre)
  **  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p141_file_name_check_partial_solve_wit_1_aux := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_1 := p141_file_name_check_partial_solve_wit_1_pure -> p141_file_name_check_partial_solve_wit_1_aux.

Definition p141_file_name_check_partial_solve_wit_2 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + (0 * sizeof(CHAR) ) )) # Char  |-> (Znth 0 (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre 0 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_3 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + ((retval - 4 ) * sizeof(CHAR) ) )) # Char  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre (retval - 4 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_4 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + ((retval - 4 ) * sizeof(CHAR) ) )) # Char  |-> (Znth (retval - 4 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre (retval - 4 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_5 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + ((retval - 3 ) * sizeof(CHAR) ) )) # Char  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre (retval - 3 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_6 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + ((retval - 3 ) * sizeof(CHAR) ) )) # Char  |-> (Znth (retval - 3 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre (retval - 3 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_7 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + ((retval - 2 ) * sizeof(CHAR) ) )) # Char  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre (retval - 2 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_8 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + ((retval - 2 ) * sizeof(CHAR) ) )) # Char  |-> (Znth (retval - 2 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre (retval - 2 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_9 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 122) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 97) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) > 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + ((retval - 1 ) * sizeof(CHAR) ) )) # Char  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre (retval - 1 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_10 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) <= 90) ” 
  &&  “ ((Znth 0 (app (l) ((cons (0) (nil)))) 0) >= 65) ” 
  &&  “ (retval >= 5) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + ((retval - 1 ) * sizeof(CHAR) ) )) # Char  |-> (Znth (retval - 1 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre (retval - 1 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_11 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_12 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_13 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) > 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_14 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) < 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p141_file_name_check_partial_solve_wit_15 := 
forall (file_name_pre: Z) (len: Z) (l: (@list Z)) (numdot: Z) (numdigit: Z) (i: Z) (suffix: Z) (alpha: Z) (c3: Z) (c2: Z) (c1: Z) (c0: Z) (w: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full file_name_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <= 57) ” 
  &&  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) >= 48) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_141_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (5 <= len) ” 
  &&  “ (w = (Znth (0) (l) (0))) ” 
  &&  “ (c0 = (Znth ((len - 4 )) (l) (0))) ” 
  &&  “ (c1 = (Znth ((len - 3 )) (l) (0))) ” 
  &&  “ (c2 = (Znth ((len - 2 )) (l) (0))) ” 
  &&  “ (c3 = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (alpha = 1) ” 
  &&  “ (suffix = 1) ” 
  &&  “ (is_alpha (Znth (0) (l) (0)) ) ” 
  &&  “ (suffix_ok l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= numdigit) ” 
  &&  “ (numdigit <= i) ” 
  &&  “ (0 <= numdot) ” 
  &&  “ (numdot <= i) ” 
  &&  “ (numdigit = (digit_count_upto (i) (l))) ” 
  &&  “ (numdot = (dot_count_upto (i) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((file_name_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i file_name_pre i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p141_file_name_check_safety_wit_1 : p141_file_name_check_safety_wit_1.
Axiom proof_of_p141_file_name_check_safety_wit_2 : p141_file_name_check_safety_wit_2.
Axiom proof_of_p141_file_name_check_safety_wit_3 : p141_file_name_check_safety_wit_3.
Axiom proof_of_p141_file_name_check_safety_wit_4 : p141_file_name_check_safety_wit_4.
Axiom proof_of_p141_file_name_check_safety_wit_5 : p141_file_name_check_safety_wit_5.
Axiom proof_of_p141_file_name_check_safety_wit_6 : p141_file_name_check_safety_wit_6.
Axiom proof_of_p141_file_name_check_safety_wit_7 : p141_file_name_check_safety_wit_7.
Axiom proof_of_p141_file_name_check_safety_wit_8 : p141_file_name_check_safety_wit_8.
Axiom proof_of_p141_file_name_check_safety_wit_9 : p141_file_name_check_safety_wit_9.
Axiom proof_of_p141_file_name_check_safety_wit_10 : p141_file_name_check_safety_wit_10.
Axiom proof_of_p141_file_name_check_safety_wit_11 : p141_file_name_check_safety_wit_11.
Axiom proof_of_p141_file_name_check_safety_wit_12 : p141_file_name_check_safety_wit_12.
Axiom proof_of_p141_file_name_check_safety_wit_13 : p141_file_name_check_safety_wit_13.
Axiom proof_of_p141_file_name_check_safety_wit_14 : p141_file_name_check_safety_wit_14.
Axiom proof_of_p141_file_name_check_safety_wit_15 : p141_file_name_check_safety_wit_15.
Axiom proof_of_p141_file_name_check_safety_wit_16 : p141_file_name_check_safety_wit_16.
Axiom proof_of_p141_file_name_check_safety_wit_17 : p141_file_name_check_safety_wit_17.
Axiom proof_of_p141_file_name_check_safety_wit_18 : p141_file_name_check_safety_wit_18.
Axiom proof_of_p141_file_name_check_safety_wit_19 : p141_file_name_check_safety_wit_19.
Axiom proof_of_p141_file_name_check_safety_wit_20 : p141_file_name_check_safety_wit_20.
Axiom proof_of_p141_file_name_check_safety_wit_21 : p141_file_name_check_safety_wit_21.
Axiom proof_of_p141_file_name_check_safety_wit_22 : p141_file_name_check_safety_wit_22.
Axiom proof_of_p141_file_name_check_safety_wit_23 : p141_file_name_check_safety_wit_23.
Axiom proof_of_p141_file_name_check_safety_wit_24 : p141_file_name_check_safety_wit_24.
Axiom proof_of_p141_file_name_check_safety_wit_25 : p141_file_name_check_safety_wit_25.
Axiom proof_of_p141_file_name_check_safety_wit_26 : p141_file_name_check_safety_wit_26.
Axiom proof_of_p141_file_name_check_safety_wit_27 : p141_file_name_check_safety_wit_27.
Axiom proof_of_p141_file_name_check_safety_wit_28 : p141_file_name_check_safety_wit_28.
Axiom proof_of_p141_file_name_check_safety_wit_29 : p141_file_name_check_safety_wit_29.
Axiom proof_of_p141_file_name_check_safety_wit_30 : p141_file_name_check_safety_wit_30.
Axiom proof_of_p141_file_name_check_safety_wit_31 : p141_file_name_check_safety_wit_31.
Axiom proof_of_p141_file_name_check_safety_wit_32 : p141_file_name_check_safety_wit_32.
Axiom proof_of_p141_file_name_check_safety_wit_33 : p141_file_name_check_safety_wit_33.
Axiom proof_of_p141_file_name_check_safety_wit_34 : p141_file_name_check_safety_wit_34.
Axiom proof_of_p141_file_name_check_safety_wit_35 : p141_file_name_check_safety_wit_35.
Axiom proof_of_p141_file_name_check_safety_wit_36 : p141_file_name_check_safety_wit_36.
Axiom proof_of_p141_file_name_check_safety_wit_37 : p141_file_name_check_safety_wit_37.
Axiom proof_of_p141_file_name_check_safety_wit_38 : p141_file_name_check_safety_wit_38.
Axiom proof_of_p141_file_name_check_safety_wit_39 : p141_file_name_check_safety_wit_39.
Axiom proof_of_p141_file_name_check_safety_wit_40 : p141_file_name_check_safety_wit_40.
Axiom proof_of_p141_file_name_check_safety_wit_41 : p141_file_name_check_safety_wit_41.
Axiom proof_of_p141_file_name_check_safety_wit_42 : p141_file_name_check_safety_wit_42.
Axiom proof_of_p141_file_name_check_safety_wit_43 : p141_file_name_check_safety_wit_43.
Axiom proof_of_p141_file_name_check_safety_wit_44 : p141_file_name_check_safety_wit_44.
Axiom proof_of_p141_file_name_check_safety_wit_45 : p141_file_name_check_safety_wit_45.
Axiom proof_of_p141_file_name_check_safety_wit_46 : p141_file_name_check_safety_wit_46.
Axiom proof_of_p141_file_name_check_safety_wit_47 : p141_file_name_check_safety_wit_47.
Axiom proof_of_p141_file_name_check_safety_wit_48 : p141_file_name_check_safety_wit_48.
Axiom proof_of_p141_file_name_check_safety_wit_49 : p141_file_name_check_safety_wit_49.
Axiom proof_of_p141_file_name_check_safety_wit_50 : p141_file_name_check_safety_wit_50.
Axiom proof_of_p141_file_name_check_safety_wit_51 : p141_file_name_check_safety_wit_51.
Axiom proof_of_p141_file_name_check_safety_wit_52 : p141_file_name_check_safety_wit_52.
Axiom proof_of_p141_file_name_check_safety_wit_53 : p141_file_name_check_safety_wit_53.
Axiom proof_of_p141_file_name_check_safety_wit_54 : p141_file_name_check_safety_wit_54.
Axiom proof_of_p141_file_name_check_safety_wit_55 : p141_file_name_check_safety_wit_55.
Axiom proof_of_p141_file_name_check_safety_wit_56 : p141_file_name_check_safety_wit_56.
Axiom proof_of_p141_file_name_check_safety_wit_57 : p141_file_name_check_safety_wit_57.
Axiom proof_of_p141_file_name_check_safety_wit_58 : p141_file_name_check_safety_wit_58.
Axiom proof_of_p141_file_name_check_safety_wit_59 : p141_file_name_check_safety_wit_59.
Axiom proof_of_p141_file_name_check_safety_wit_60 : p141_file_name_check_safety_wit_60.
Axiom proof_of_p141_file_name_check_safety_wit_61 : p141_file_name_check_safety_wit_61.
Axiom proof_of_p141_file_name_check_safety_wit_62 : p141_file_name_check_safety_wit_62.
Axiom proof_of_p141_file_name_check_safety_wit_63 : p141_file_name_check_safety_wit_63.
Axiom proof_of_p141_file_name_check_safety_wit_64 : p141_file_name_check_safety_wit_64.
Axiom proof_of_p141_file_name_check_safety_wit_65 : p141_file_name_check_safety_wit_65.
Axiom proof_of_p141_file_name_check_safety_wit_66 : p141_file_name_check_safety_wit_66.
Axiom proof_of_p141_file_name_check_safety_wit_67 : p141_file_name_check_safety_wit_67.
Axiom proof_of_p141_file_name_check_safety_wit_68 : p141_file_name_check_safety_wit_68.
Axiom proof_of_p141_file_name_check_safety_wit_69 : p141_file_name_check_safety_wit_69.
Axiom proof_of_p141_file_name_check_safety_wit_70 : p141_file_name_check_safety_wit_70.
Axiom proof_of_p141_file_name_check_safety_wit_71 : p141_file_name_check_safety_wit_71.
Axiom proof_of_p141_file_name_check_safety_wit_72 : p141_file_name_check_safety_wit_72.
Axiom proof_of_p141_file_name_check_safety_wit_73 : p141_file_name_check_safety_wit_73.
Axiom proof_of_p141_file_name_check_safety_wit_74 : p141_file_name_check_safety_wit_74.
Axiom proof_of_p141_file_name_check_safety_wit_75 : p141_file_name_check_safety_wit_75.
Axiom proof_of_p141_file_name_check_safety_wit_76 : p141_file_name_check_safety_wit_76.
Axiom proof_of_p141_file_name_check_safety_wit_77 : p141_file_name_check_safety_wit_77.
Axiom proof_of_p141_file_name_check_safety_wit_78 : p141_file_name_check_safety_wit_78.
Axiom proof_of_p141_file_name_check_safety_wit_79 : p141_file_name_check_safety_wit_79.
Axiom proof_of_p141_file_name_check_safety_wit_80 : p141_file_name_check_safety_wit_80.
Axiom proof_of_p141_file_name_check_safety_wit_81 : p141_file_name_check_safety_wit_81.
Axiom proof_of_p141_file_name_check_safety_wit_82 : p141_file_name_check_safety_wit_82.
Axiom proof_of_p141_file_name_check_safety_wit_83 : p141_file_name_check_safety_wit_83.
Axiom proof_of_p141_file_name_check_safety_wit_84 : p141_file_name_check_safety_wit_84.
Axiom proof_of_p141_file_name_check_safety_wit_85 : p141_file_name_check_safety_wit_85.
Axiom proof_of_p141_file_name_check_safety_wit_86 : p141_file_name_check_safety_wit_86.
Axiom proof_of_p141_file_name_check_safety_wit_87 : p141_file_name_check_safety_wit_87.
Axiom proof_of_p141_file_name_check_safety_wit_88 : p141_file_name_check_safety_wit_88.
Axiom proof_of_p141_file_name_check_safety_wit_89 : p141_file_name_check_safety_wit_89.
Axiom proof_of_p141_file_name_check_safety_wit_90 : p141_file_name_check_safety_wit_90.
Axiom proof_of_p141_file_name_check_safety_wit_91 : p141_file_name_check_safety_wit_91.
Axiom proof_of_p141_file_name_check_safety_wit_92 : p141_file_name_check_safety_wit_92.
Axiom proof_of_p141_file_name_check_safety_wit_93 : p141_file_name_check_safety_wit_93.
Axiom proof_of_p141_file_name_check_safety_wit_94 : p141_file_name_check_safety_wit_94.
Axiom proof_of_p141_file_name_check_safety_wit_95 : p141_file_name_check_safety_wit_95.
Axiom proof_of_p141_file_name_check_safety_wit_96 : p141_file_name_check_safety_wit_96.
Axiom proof_of_p141_file_name_check_safety_wit_97 : p141_file_name_check_safety_wit_97.
Axiom proof_of_p141_file_name_check_safety_wit_98 : p141_file_name_check_safety_wit_98.
Axiom proof_of_p141_file_name_check_safety_wit_99 : p141_file_name_check_safety_wit_99.
Axiom proof_of_p141_file_name_check_safety_wit_100 : p141_file_name_check_safety_wit_100.
Axiom proof_of_p141_file_name_check_safety_wit_101 : p141_file_name_check_safety_wit_101.
Axiom proof_of_p141_file_name_check_safety_wit_102 : p141_file_name_check_safety_wit_102.
Axiom proof_of_p141_file_name_check_safety_wit_103 : p141_file_name_check_safety_wit_103.
Axiom proof_of_p141_file_name_check_safety_wit_104 : p141_file_name_check_safety_wit_104.
Axiom proof_of_p141_file_name_check_safety_wit_105 : p141_file_name_check_safety_wit_105.
Axiom proof_of_p141_file_name_check_safety_wit_106 : p141_file_name_check_safety_wit_106.
Axiom proof_of_p141_file_name_check_safety_wit_107 : p141_file_name_check_safety_wit_107.
Axiom proof_of_p141_file_name_check_safety_wit_108 : p141_file_name_check_safety_wit_108.
Axiom proof_of_p141_file_name_check_safety_wit_109 : p141_file_name_check_safety_wit_109.
Axiom proof_of_p141_file_name_check_safety_wit_110 : p141_file_name_check_safety_wit_110.
Axiom proof_of_p141_file_name_check_safety_wit_111 : p141_file_name_check_safety_wit_111.
Axiom proof_of_p141_file_name_check_safety_wit_112 : p141_file_name_check_safety_wit_112.
Axiom proof_of_p141_file_name_check_safety_wit_113 : p141_file_name_check_safety_wit_113.
Axiom proof_of_p141_file_name_check_safety_wit_114 : p141_file_name_check_safety_wit_114.
Axiom proof_of_p141_file_name_check_safety_wit_115 : p141_file_name_check_safety_wit_115.
Axiom proof_of_p141_file_name_check_safety_wit_116 : p141_file_name_check_safety_wit_116.
Axiom proof_of_p141_file_name_check_safety_wit_117 : p141_file_name_check_safety_wit_117.
Axiom proof_of_p141_file_name_check_safety_wit_118 : p141_file_name_check_safety_wit_118.
Axiom proof_of_p141_file_name_check_safety_wit_119 : p141_file_name_check_safety_wit_119.
Axiom proof_of_p141_file_name_check_safety_wit_120 : p141_file_name_check_safety_wit_120.
Axiom proof_of_p141_file_name_check_safety_wit_121 : p141_file_name_check_safety_wit_121.
Axiom proof_of_p141_file_name_check_safety_wit_122 : p141_file_name_check_safety_wit_122.
Axiom proof_of_p141_file_name_check_safety_wit_123 : p141_file_name_check_safety_wit_123.
Axiom proof_of_p141_file_name_check_safety_wit_124 : p141_file_name_check_safety_wit_124.
Axiom proof_of_p141_file_name_check_safety_wit_125 : p141_file_name_check_safety_wit_125.
Axiom proof_of_p141_file_name_check_safety_wit_126 : p141_file_name_check_safety_wit_126.
Axiom proof_of_p141_file_name_check_safety_wit_127 : p141_file_name_check_safety_wit_127.
Axiom proof_of_p141_file_name_check_safety_wit_128 : p141_file_name_check_safety_wit_128.
Axiom proof_of_p141_file_name_check_safety_wit_129 : p141_file_name_check_safety_wit_129.
Axiom proof_of_p141_file_name_check_safety_wit_130 : p141_file_name_check_safety_wit_130.
Axiom proof_of_p141_file_name_check_safety_wit_131 : p141_file_name_check_safety_wit_131.
Axiom proof_of_p141_file_name_check_safety_wit_132 : p141_file_name_check_safety_wit_132.
Axiom proof_of_p141_file_name_check_safety_wit_133 : p141_file_name_check_safety_wit_133.
Axiom proof_of_p141_file_name_check_safety_wit_134 : p141_file_name_check_safety_wit_134.
Axiom proof_of_p141_file_name_check_safety_wit_135 : p141_file_name_check_safety_wit_135.
Axiom proof_of_p141_file_name_check_safety_wit_136 : p141_file_name_check_safety_wit_136.
Axiom proof_of_p141_file_name_check_safety_wit_137 : p141_file_name_check_safety_wit_137.
Axiom proof_of_p141_file_name_check_safety_wit_138 : p141_file_name_check_safety_wit_138.
Axiom proof_of_p141_file_name_check_safety_wit_139 : p141_file_name_check_safety_wit_139.
Axiom proof_of_p141_file_name_check_safety_wit_140 : p141_file_name_check_safety_wit_140.
Axiom proof_of_p141_file_name_check_safety_wit_141 : p141_file_name_check_safety_wit_141.
Axiom proof_of_p141_file_name_check_safety_wit_142 : p141_file_name_check_safety_wit_142.
Axiom proof_of_p141_file_name_check_safety_wit_143 : p141_file_name_check_safety_wit_143.
Axiom proof_of_p141_file_name_check_safety_wit_144 : p141_file_name_check_safety_wit_144.
Axiom proof_of_p141_file_name_check_safety_wit_145 : p141_file_name_check_safety_wit_145.
Axiom proof_of_p141_file_name_check_safety_wit_146 : p141_file_name_check_safety_wit_146.
Axiom proof_of_p141_file_name_check_safety_wit_147 : p141_file_name_check_safety_wit_147.
Axiom proof_of_p141_file_name_check_safety_wit_148 : p141_file_name_check_safety_wit_148.
Axiom proof_of_p141_file_name_check_safety_wit_149 : p141_file_name_check_safety_wit_149.
Axiom proof_of_p141_file_name_check_safety_wit_150 : p141_file_name_check_safety_wit_150.
Axiom proof_of_p141_file_name_check_safety_wit_151 : p141_file_name_check_safety_wit_151.
Axiom proof_of_p141_file_name_check_safety_wit_152 : p141_file_name_check_safety_wit_152.
Axiom proof_of_p141_file_name_check_safety_wit_153 : p141_file_name_check_safety_wit_153.
Axiom proof_of_p141_file_name_check_safety_wit_154 : p141_file_name_check_safety_wit_154.
Axiom proof_of_p141_file_name_check_safety_wit_155 : p141_file_name_check_safety_wit_155.
Axiom proof_of_p141_file_name_check_safety_wit_156 : p141_file_name_check_safety_wit_156.
Axiom proof_of_p141_file_name_check_safety_wit_157 : p141_file_name_check_safety_wit_157.
Axiom proof_of_p141_file_name_check_safety_wit_158 : p141_file_name_check_safety_wit_158.
Axiom proof_of_p141_file_name_check_safety_wit_159 : p141_file_name_check_safety_wit_159.
Axiom proof_of_p141_file_name_check_safety_wit_160 : p141_file_name_check_safety_wit_160.
Axiom proof_of_p141_file_name_check_safety_wit_161 : p141_file_name_check_safety_wit_161.
Axiom proof_of_p141_file_name_check_safety_wit_162 : p141_file_name_check_safety_wit_162.
Axiom proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Axiom proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Axiom proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Axiom proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Axiom proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Axiom proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Axiom proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Axiom proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Axiom proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Axiom proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Axiom proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Axiom proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Axiom proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Axiom proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Axiom proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Axiom proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Axiom proof_of_p141_file_name_check_return_wit_7 : p141_file_name_check_return_wit_7.
Axiom proof_of_p141_file_name_check_return_wit_8 : p141_file_name_check_return_wit_8.
Axiom proof_of_p141_file_name_check_return_wit_9 : p141_file_name_check_return_wit_9.
Axiom proof_of_p141_file_name_check_return_wit_10 : p141_file_name_check_return_wit_10.
Axiom proof_of_p141_file_name_check_return_wit_11 : p141_file_name_check_return_wit_11.
Axiom proof_of_p141_file_name_check_return_wit_12 : p141_file_name_check_return_wit_12.
Axiom proof_of_p141_file_name_check_return_wit_13 : p141_file_name_check_return_wit_13.
Axiom proof_of_p141_file_name_check_return_wit_14 : p141_file_name_check_return_wit_14.
Axiom proof_of_p141_file_name_check_return_wit_15 : p141_file_name_check_return_wit_15.
Axiom proof_of_p141_file_name_check_return_wit_16 : p141_file_name_check_return_wit_16.
Axiom proof_of_p141_file_name_check_return_wit_17 : p141_file_name_check_return_wit_17.
Axiom proof_of_p141_file_name_check_return_wit_18 : p141_file_name_check_return_wit_18.
Axiom proof_of_p141_file_name_check_return_wit_19 : p141_file_name_check_return_wit_19.
Axiom proof_of_p141_file_name_check_return_wit_20 : p141_file_name_check_return_wit_20.
Axiom proof_of_p141_file_name_check_return_wit_21 : p141_file_name_check_return_wit_21.
Axiom proof_of_p141_file_name_check_return_wit_22 : p141_file_name_check_return_wit_22.
Axiom proof_of_p141_file_name_check_return_wit_23 : p141_file_name_check_return_wit_23.
Axiom proof_of_p141_file_name_check_partial_solve_wit_1_pure : p141_file_name_check_partial_solve_wit_1_pure.
Axiom proof_of_p141_file_name_check_partial_solve_wit_1 : p141_file_name_check_partial_solve_wit_1.
Axiom proof_of_p141_file_name_check_partial_solve_wit_2 : p141_file_name_check_partial_solve_wit_2.
Axiom proof_of_p141_file_name_check_partial_solve_wit_3 : p141_file_name_check_partial_solve_wit_3.
Axiom proof_of_p141_file_name_check_partial_solve_wit_4 : p141_file_name_check_partial_solve_wit_4.
Axiom proof_of_p141_file_name_check_partial_solve_wit_5 : p141_file_name_check_partial_solve_wit_5.
Axiom proof_of_p141_file_name_check_partial_solve_wit_6 : p141_file_name_check_partial_solve_wit_6.
Axiom proof_of_p141_file_name_check_partial_solve_wit_7 : p141_file_name_check_partial_solve_wit_7.
Axiom proof_of_p141_file_name_check_partial_solve_wit_8 : p141_file_name_check_partial_solve_wit_8.
Axiom proof_of_p141_file_name_check_partial_solve_wit_9 : p141_file_name_check_partial_solve_wit_9.
Axiom proof_of_p141_file_name_check_partial_solve_wit_10 : p141_file_name_check_partial_solve_wit_10.
Axiom proof_of_p141_file_name_check_partial_solve_wit_11 : p141_file_name_check_partial_solve_wit_11.
Axiom proof_of_p141_file_name_check_partial_solve_wit_12 : p141_file_name_check_partial_solve_wit_12.
Axiom proof_of_p141_file_name_check_partial_solve_wit_13 : p141_file_name_check_partial_solve_wit_13.
Axiom proof_of_p141_file_name_check_partial_solve_wit_14 : p141_file_name_check_partial_solve_wit_14.
Axiom proof_of_p141_file_name_check_partial_solve_wit_15 : p141_file_name_check_partial_solve_wit_15.

End VC_Correct.
