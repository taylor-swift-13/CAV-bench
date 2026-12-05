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
Require Import p134_check_if_last_char_is_a_letter.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p134_check_if_last_char_is_a_letter -----*)

Definition p134_check_if_last_char_is_a_letter_safety_wit_1 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_2 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_3 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "chr" ) )) # Int  |->_)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_4 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "chr" ) )) # Int  |->_)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_5 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (65 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 65) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_6 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : (retval <> 0)) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_134_pre l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_7 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH2 : (retval <> 0)) (PreH3 : (retval = len)) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_134_pre l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (90 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 90) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_8 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (retval <> 0)) (PreH4 : (retval = len)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (ascii_range l )) (PreH10 : (problem_134_pre l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (97 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 97) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_9 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (retval <> 0)) (PreH5 : (retval = len)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (ascii_range l )) (PreH11 : (problem_134_pre l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_10 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH3 : (retval <> 0)) (PreH4 : (retval = len)) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (ascii_range l )) (PreH10 : (problem_134_pre l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_11 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (retval <> 0)) (PreH5 : (retval = len)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (ascii_range l )) (PreH11 : (problem_134_pre l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (122 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 122) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_12 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (retval <> 0)) (PreH5 : (retval = len)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (ascii_range l )) (PreH11 : (problem_134_pre l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ False ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_13 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_14 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (retval <> 0)) (PreH5 : (retval = len)) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (ascii_range l )) (PreH11 : (problem_134_pre l )) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_15 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_16 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_17 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "chr" ) )) # Int  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_18 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : (1 < len)) (PreH2 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH3 : (is_alpha chr )) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_134_pre l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((len - 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len - 2 )) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_19 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : (1 < len)) (PreH2 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH3 : (is_alpha chr )) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_134_pre l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "chr" ) )) # Int  |-> chr)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_20 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : (1 < len)) (PreH2 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH3 : (is_alpha chr )) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_134_pre l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "chr" ) )) # Int  |-> (Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_21 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "chr" ) )) # Int  |-> (Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p134_check_if_last_char_is_a_letter_safety_wit_22 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "chr" ) )) # Int  |-> (Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p134_check_if_last_char_is_a_letter_entail_wit_1_1 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (1 < len) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (is_alpha (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_134_pre l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (is_alpha (Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ) ” 
  &&  “ ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((len - 1 )) (l) (0))) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_entail_wit_1_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_entail_wit_1_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (is_alpha (Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )
.

Definition p134_check_if_last_char_is_a_letter_entail_wit_1_1_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((len - 1 )) (l) (0)))
.

Definition p134_check_if_last_char_is_a_letter_entail_wit_1_2 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (1 < len) ” 
  &&  “ ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (is_alpha (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_134_pre l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (is_alpha (Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) ) ” 
  &&  “ ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((len - 1 )) (l) (0))) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_entail_wit_1_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_entail_wit_1_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (is_alpha (Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) )
.

Definition p134_check_if_last_char_is_a_letter_entail_wit_1_2_split_goal_3 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  ((Znth (len - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) = (Znth ((len - 1 )) (l) (0)))
.

Definition p134_check_if_last_char_is_a_letter_return_wit_1 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_134_spec l 0 ) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_134_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_return_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (problem_134_spec l 0 )
.

Definition p134_check_if_last_char_is_a_letter_return_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) <> 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_return_wit_2 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_134_spec l 1 ) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_134_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_return_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (problem_134_spec l 1 )
.

Definition p134_check_if_last_char_is_a_letter_return_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : ((Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0) = 32)) (PreH2 : (1 < len)) (PreH3 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH4 : (is_alpha chr )) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_134_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_return_wit_3 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_134_spec l 1 ) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_134_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_return_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_134_spec l 1 )
.

Definition p134_check_if_last_char_is_a_letter_return_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_return_wit_4 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_134_spec l 1 ) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_134_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_return_wit_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_134_spec l 1 )
.

Definition p134_check_if_last_char_is_a_letter_return_wit_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) <= 122)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH5 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH6 : (retval <> 0)) (PreH7 : (retval = len)) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((Zlength (l)) = len)) (PreH12 : (ascii_range l )) (PreH13 : (problem_134_pre l )) (PreH14 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_return_wit_5 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_134_spec l 0 ) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_134_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_return_wit_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_134_spec l 0 )
.

Definition p134_check_if_last_char_is_a_letter_return_wit_5_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 122)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 97)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH4 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH5 : (retval <> 0)) (PreH6 : (retval = len)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (ascii_range l )) (PreH12 : (problem_134_pre l )) (PreH13 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_return_wit_6 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (retval <> 0)) (PreH5 : (retval = len)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (ascii_range l )) (PreH11 : (problem_134_pre l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_134_spec l 0 ) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (retval <> 0)) (PreH5 : (retval = len)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (ascii_range l )) (PreH11 : (problem_134_pre l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_134_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_return_wit_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (retval <> 0)) (PreH5 : (retval = len)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (ascii_range l )) (PreH11 : (problem_134_pre l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_134_spec l 0 )
.

Definition p134_check_if_last_char_is_a_letter_return_wit_6_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 97)) (PreH2 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) > 90)) (PreH3 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) >= 65)) (PreH4 : (retval <> 0)) (PreH5 : (retval = len)) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (ascii_range l )) (PreH11 : (problem_134_pre l )) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_return_wit_7 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : (retval <> 0)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_134_pre l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_134_spec l 0 ) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : (retval <> 0)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_134_pre l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_134_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_return_wit_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : (retval <> 0)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_134_pre l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_134_spec l 0 )
.

Definition p134_check_if_last_char_is_a_letter_return_wit_7_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : ((Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0) < 65)) (PreH2 : (retval <> 0)) (PreH3 : (retval = len)) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_134_pre l )) (PreH10 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_return_wit_8 := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_134_spec l 0 ) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_134_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p134_check_if_last_char_is_a_letter_return_wit_8_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_134_spec l 0 )
.

Definition p134_check_if_last_char_is_a_letter_return_wit_8_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p134_check_if_last_char_is_a_letter_partial_solve_wit_1_pure := 
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (ascii_range l )) (PreH5 : (problem_134_pre l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_134_pre l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p134_check_if_last_char_is_a_letter_partial_solve_wit_1_pure_split_goal_1 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_134_pre l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "txt" ) )) # Ptr  |-> txt_pre)
  **  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p134_check_if_last_char_is_a_letter_partial_solve_wit_1_aux := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (ascii_range l )) (PreH5 : (problem_134_pre l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_134_pre l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p134_check_if_last_char_is_a_letter_partial_solve_wit_1 := p134_check_if_last_char_is_a_letter_partial_solve_wit_1_pure -> p134_check_if_last_char_is_a_letter_partial_solve_wit_1_aux.

Definition p134_check_if_last_char_is_a_letter_partial_solve_wit_2 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_134_pre l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (retval <> 0) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_134_pre l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((txt_pre + ((retval - 1 ) * sizeof(CHAR)))) # Char  |-> (Znth (retval - 1 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i txt_pre (retval - 1 ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p134_check_if_last_char_is_a_letter_partial_solve_wit_3 := 
forall (txt_pre: Z) (len: Z) (l: (@list Z)) (chr: Z) (PreH1 : (1 < len)) (PreH2 : (chr = (Znth ((len - 1 )) (l) (0)))) (PreH3 : (is_alpha chr )) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_134_pre l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  (CharArray.full txt_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 < len) ” 
  &&  “ (chr = (Znth ((len - 1 )) (l) (0))) ” 
  &&  “ (is_alpha chr ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_134_pre l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((txt_pre + ((len - 2 ) * sizeof(CHAR)))) # Char  |-> (Znth (len - 2 ) (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i txt_pre (len - 2 ) 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_1 : p134_check_if_last_char_is_a_letter_safety_wit_1.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_2 : p134_check_if_last_char_is_a_letter_safety_wit_2.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_3 : p134_check_if_last_char_is_a_letter_safety_wit_3.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_4 : p134_check_if_last_char_is_a_letter_safety_wit_4.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_5 : p134_check_if_last_char_is_a_letter_safety_wit_5.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_6 : p134_check_if_last_char_is_a_letter_safety_wit_6.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_7 : p134_check_if_last_char_is_a_letter_safety_wit_7.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_8 : p134_check_if_last_char_is_a_letter_safety_wit_8.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_9 : p134_check_if_last_char_is_a_letter_safety_wit_9.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_10 : p134_check_if_last_char_is_a_letter_safety_wit_10.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_11 : p134_check_if_last_char_is_a_letter_safety_wit_11.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_12 : p134_check_if_last_char_is_a_letter_safety_wit_12.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_13 : p134_check_if_last_char_is_a_letter_safety_wit_13.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_14 : p134_check_if_last_char_is_a_letter_safety_wit_14.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_15 : p134_check_if_last_char_is_a_letter_safety_wit_15.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_16 : p134_check_if_last_char_is_a_letter_safety_wit_16.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_17 : p134_check_if_last_char_is_a_letter_safety_wit_17.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_18 : p134_check_if_last_char_is_a_letter_safety_wit_18.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_19 : p134_check_if_last_char_is_a_letter_safety_wit_19.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_20 : p134_check_if_last_char_is_a_letter_safety_wit_20.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_21 : p134_check_if_last_char_is_a_letter_safety_wit_21.
Axiom proof_of_p134_check_if_last_char_is_a_letter_safety_wit_22 : p134_check_if_last_char_is_a_letter_safety_wit_22.
Axiom proof_of_p134_check_if_last_char_is_a_letter_entail_wit_1_1 : p134_check_if_last_char_is_a_letter_entail_wit_1_1.
Axiom proof_of_p134_check_if_last_char_is_a_letter_entail_wit_1_2 : p134_check_if_last_char_is_a_letter_entail_wit_1_2.
Axiom proof_of_p134_check_if_last_char_is_a_letter_return_wit_1 : p134_check_if_last_char_is_a_letter_return_wit_1.
Axiom proof_of_p134_check_if_last_char_is_a_letter_return_wit_2 : p134_check_if_last_char_is_a_letter_return_wit_2.
Axiom proof_of_p134_check_if_last_char_is_a_letter_return_wit_3 : p134_check_if_last_char_is_a_letter_return_wit_3.
Axiom proof_of_p134_check_if_last_char_is_a_letter_return_wit_4 : p134_check_if_last_char_is_a_letter_return_wit_4.
Axiom proof_of_p134_check_if_last_char_is_a_letter_return_wit_5 : p134_check_if_last_char_is_a_letter_return_wit_5.
Axiom proof_of_p134_check_if_last_char_is_a_letter_return_wit_6 : p134_check_if_last_char_is_a_letter_return_wit_6.
Axiom proof_of_p134_check_if_last_char_is_a_letter_return_wit_7 : p134_check_if_last_char_is_a_letter_return_wit_7.
Axiom proof_of_p134_check_if_last_char_is_a_letter_return_wit_8 : p134_check_if_last_char_is_a_letter_return_wit_8.
Axiom proof_of_p134_check_if_last_char_is_a_letter_partial_solve_wit_1_pure : p134_check_if_last_char_is_a_letter_partial_solve_wit_1_pure.
Axiom proof_of_p134_check_if_last_char_is_a_letter_partial_solve_wit_1 : p134_check_if_last_char_is_a_letter_partial_solve_wit_1.
Axiom proof_of_p134_check_if_last_char_is_a_letter_partial_solve_wit_2 : p134_check_if_last_char_is_a_letter_partial_solve_wit_2.
Axiom proof_of_p134_check_if_last_char_is_a_letter_partial_solve_wit_3 : p134_check_if_last_char_is_a_letter_partial_solve_wit_3.

End VC_Correct.
