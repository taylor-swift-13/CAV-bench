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
Require Import p061_correct_bracketing.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p061_correct_bracketing -----*)

Definition p061_correct_bracketing_safety_wit_1 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (ascii_range l )) (PreH5 : (problem_61_pre l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "level" ) )) # Int  |->_)
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_2 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_3 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_61_pre l )) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= level)) (PreH10 : (level <= i)) (PreH11 : (level = (paren_level_upto (i) (l)))) (PreH12 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (40 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 40) ”
.

Definition p061_correct_bracketing_safety_wit_4 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ ((level + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level + 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_5 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p061_correct_bracketing_safety_wit_6 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (41 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 41) ”
.

Definition p061_correct_bracketing_safety_wit_7 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ ((level - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (level - 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_8 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p061_correct_bracketing_safety_wit_9 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_10 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_11 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 41)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_12 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level + 1 ) < 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
|--
  “ False ”
.

Definition p061_correct_bracketing_safety_wit_13 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level < 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ False ”
.

Definition p061_correct_bracketing_safety_wit_14 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) < 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_15 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level + 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_16 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> (level - 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_17 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p061_correct_bracketing_safety_wit_18 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_61_pre l )) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= level)) (PreH10 : (level <= i)) (PreH11 : (level = (paren_level_upto (i) (l)))) (PreH12 : (paren_nonnegative_prefix i l )) ,
  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_19 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level <> 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p061_correct_bracketing_safety_wit_20 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level = 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "level" ) )) # Int  |-> level)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p061_correct_bracketing_entail_wit_1 := 
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_61_pre l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (paren_level_upto (0) (l))) ” 
  &&  “ (paren_nonnegative_prefix 0 l ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (paren_nonnegative_prefix 0 l ) ” 
  &&  “ (0 = (paren_level_upto (0) (l))) ”
  &&  emp
).

Definition p061_correct_bracketing_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (paren_nonnegative_prefix 0 l )
.

Definition p061_correct_bracketing_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (0 = (paren_level_upto (0) (l)))
.

Definition p061_correct_bracketing_entail_wit_2_1 := 
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level + 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_61_pre l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (level + 1 )) ” 
  &&  “ ((level + 1 ) <= (i + 1 )) ” 
  &&  “ ((level + 1 ) = (paren_level_upto ((i + 1 )) (l))) ” 
  &&  “ (paren_nonnegative_prefix (i + 1 ) l ) ”
  &&  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level + 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  TT && emp 
|--
  “ (paren_nonnegative_prefix (i + 1 ) l ) ” 
  &&  “ ((level + 1 ) = (paren_level_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p061_correct_bracketing_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level + 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  (paren_nonnegative_prefix (i + 1 ) l )
.

Definition p061_correct_bracketing_entail_wit_2_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level + 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 40)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= level)) (PreH12 : (level <= i)) (PreH13 : (level = (paren_level_upto (i) (l)))) (PreH14 : (paren_nonnegative_prefix i l )) ,
  ((level + 1 ) = (paren_level_upto ((i + 1 )) (l)))
.

Definition p061_correct_bracketing_entail_wit_2_2 := 
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_61_pre l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (level - 1 )) ” 
  &&  “ ((level - 1 ) <= (i + 1 )) ” 
  &&  “ ((level - 1 ) = (paren_level_upto ((i + 1 )) (l))) ” 
  &&  “ (paren_nonnegative_prefix (i + 1 ) l ) ”
  &&  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  TT && emp 
|--
  “ (paren_nonnegative_prefix (i + 1 ) l ) ” 
  &&  “ ((level - 1 ) = (paren_level_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p061_correct_bracketing_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (paren_nonnegative_prefix (i + 1 ) l )
.

Definition p061_correct_bracketing_entail_wit_2_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  ((level - 1 ) = (paren_level_upto ((i + 1 )) (l)))
.

Definition p061_correct_bracketing_entail_wit_2_3 := 
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_61_pre l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= (i + 1 )) ” 
  &&  “ (level = (paren_level_upto ((i + 1 )) (l))) ” 
  &&  “ (paren_nonnegative_prefix (i + 1 ) l ) ”
  &&  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  TT && emp 
|--
  “ (paren_nonnegative_prefix (i + 1 ) l ) ” 
  &&  “ (level = (paren_level_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p061_correct_bracketing_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (paren_nonnegative_prefix (i + 1 ) l )
.

Definition p061_correct_bracketing_entail_wit_2_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level >= 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (level = (paren_level_upto ((i + 1 )) (l)))
.

Definition p061_correct_bracketing_return_wit_1 := 
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level = 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_61_spec l 1 ) ”
  &&  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level = 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  TT && emp 
|--
  “ (problem_61_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p061_correct_bracketing_return_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level = 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (problem_61_spec l 1 )
.

Definition p061_correct_bracketing_return_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level = 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p061_correct_bracketing_return_wit_2 := 
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level <> 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_61_spec l 0 ) ”
  &&  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level <> 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  TT && emp 
|--
  “ (problem_61_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p061_correct_bracketing_return_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level <> 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (problem_61_spec l 0 )
.

Definition p061_correct_bracketing_return_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (level <> 0)) (PreH2 : (i >= len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p061_correct_bracketing_return_wit_3 := 
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) < 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_61_spec l 0 ) ”
  &&  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) < 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  TT && emp 
|--
  “ (problem_61_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p061_correct_bracketing_return_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) < 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  (problem_61_spec l 0 )
.

Definition p061_correct_bracketing_return_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((level - 1 ) < 0)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 41)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (ascii_range l )) (PreH9 : (problem_61_pre l )) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= level)) (PreH13 : (level <= i)) (PreH14 : (level = (paren_level_upto (i) (l)))) (PreH15 : (paren_nonnegative_prefix i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p061_correct_bracketing_partial_solve_wit_1_pure := 
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (ascii_range l )) (PreH5 : (problem_61_pre l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p061_correct_bracketing_partial_solve_wit_1_pure_split_goal_1 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (ascii_range l )) (PreH8 : (problem_61_pre l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "level" ) )) # Int  |-> 0)
  **  ((( &( "brackets" ) )) # Ptr  |-> brackets_pre)
  **  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p061_correct_bracketing_partial_solve_wit_1_aux := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (ascii_range l )) (PreH5 : (problem_61_pre l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_61_pre l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p061_correct_bracketing_partial_solve_wit_1 := p061_correct_bracketing_partial_solve_wit_1_pure -> p061_correct_bracketing_partial_solve_wit_1_aux.

Definition p061_correct_bracketing_partial_solve_wit_2 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (ascii_range l )) (PreH6 : (problem_61_pre l )) (PreH7 : (0 <= i)) (PreH8 : (i <= len)) (PreH9 : (0 <= level)) (PreH10 : (level <= i)) (PreH11 : (level = (paren_level_upto (i) (l)))) (PreH12 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_61_pre l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (paren_level_upto (i) (l))) ” 
  &&  “ (paren_nonnegative_prefix i l ) ”
  &&  (((brackets_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i brackets_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p061_correct_bracketing_partial_solve_wit_3 := 
forall (brackets_pre: Z) (len: Z) (l: (@list Z)) (level: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (ascii_range l )) (PreH7 : (problem_61_pre l )) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= level)) (PreH11 : (level <= i)) (PreH12 : (level = (paren_level_upto (i) (l)))) (PreH13 : (paren_nonnegative_prefix i l )) ,
  (CharArray.full brackets_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 40) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (problem_61_pre l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= level) ” 
  &&  “ (level <= i) ” 
  &&  “ (level = (paren_level_upto (i) (l))) ” 
  &&  “ (paren_nonnegative_prefix i l ) ”
  &&  (((brackets_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i brackets_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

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
Axiom proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Axiom proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Axiom proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Axiom proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Axiom proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Axiom proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Axiom proof_of_p061_correct_bracketing_partial_solve_wit_1_pure : p061_correct_bracketing_partial_solve_wit_1_pure.
Axiom proof_of_p061_correct_bracketing_partial_solve_wit_1 : p061_correct_bracketing_partial_solve_wit_1.
Axiom proof_of_p061_correct_bracketing_partial_solve_wit_2 : p061_correct_bracketing_partial_solve_wit_2.
Axiom proof_of_p061_correct_bracketing_partial_solve_wit_3 : p061_correct_bracketing_partial_solve_wit_3.

End VC_Correct.
