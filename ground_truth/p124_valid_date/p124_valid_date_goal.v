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
Require Import p124_valid_date.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p124_valid_date -----*)

Definition p124_valid_date_safety_wit_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p124_valid_date_safety_wit_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 10)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_3 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 10)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_4 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (n = 10)) (PreH2 : (len = 10)) (PreH3 : ((Zlength (l)) = 10)) (PreH4 : (problem_124_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH7 : (0 <= i)) (PreH8 : (i <= 10)) (PreH9 : (date_prefix_valid i l )) ,
  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p124_valid_date_safety_wit_5 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i < 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p124_valid_date_safety_wit_6 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i <> 2)) (PreH2 : (i < 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition p124_valid_date_safety_wit_7 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i = 2)) (PreH2 : (i < 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p124_valid_date_safety_wit_8 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i = 5)) (PreH2 : (i <> 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (45 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 45) ”
.

Definition p124_valid_date_safety_wit_9 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_10 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_11 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i <> 5)) (PreH2 : (i <> 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p124_valid_date_safety_wit_12 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH2 : (i <> 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (57 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 57) ”
.

Definition p124_valid_date_safety_wit_13 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 48)) (PreH2 : (i <> 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_14 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_15 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p124_valid_date_safety_wit_16 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p124_valid_date_safety_wit_17 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p124_valid_date_safety_wit_18 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
).

Definition p124_valid_date_safety_wit_18_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ”
.

Definition p124_valid_date_safety_wit_18_split_goal_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
.

Definition p124_valid_date_safety_wit_19 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
).

Definition p124_valid_date_safety_wit_19_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ”
.

Definition p124_valid_date_safety_wit_19_split_goal_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
.

Definition p124_valid_date_safety_wit_20 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 )) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 )) ”
).

Definition p124_valid_date_safety_wit_20_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) <= INT_MAX) ”
.

Definition p124_valid_date_safety_wit_20_split_goal_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= (((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 )) ”
.

Definition p124_valid_date_safety_wit_21 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
).

Definition p124_valid_date_safety_wit_21_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ”
.

Definition p124_valid_date_safety_wit_21_split_goal_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= ((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
.

Definition p124_valid_date_safety_wit_22 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_23 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p124_valid_date_safety_wit_24 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p124_valid_date_safety_wit_25 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p124_valid_date_safety_wit_26 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p124_valid_date_safety_wit_27 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
).

Definition p124_valid_date_safety_wit_27_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ”
.

Definition p124_valid_date_safety_wit_27_split_goal_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
.

Definition p124_valid_date_safety_wit_28 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
).

Definition p124_valid_date_safety_wit_28_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ”
.

Definition p124_valid_date_safety_wit_28_split_goal_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
.

Definition p124_valid_date_safety_wit_29 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 )) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 )) ”
).

Definition p124_valid_date_safety_wit_29_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) <= INT_MAX) ”
.

Definition p124_valid_date_safety_wit_29_split_goal_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= (((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 )) ”
.

Definition p124_valid_date_safety_wit_30 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
).

Definition p124_valid_date_safety_wit_30_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ”
.

Definition p124_valid_date_safety_wit_30_split_goal_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((INT_MIN) <= ((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
.

Definition p124_valid_date_safety_wit_31 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  ((( &( "dd" ) )) # Int  |->_)
  **  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p124_valid_date_safety_wit_32 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p124_valid_date_safety_wit_33 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p124_valid_date_safety_wit_34 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p124_valid_date_safety_wit_35 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |->_)
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p124_valid_date_safety_wit_36 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p124_valid_date_safety_wit_37 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH2 : (i >= 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (12 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 12) ”
.

Definition p124_valid_date_safety_wit_38 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (i >= 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_39 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 12)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (i >= 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_40 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (i >= 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p124_valid_date_safety_wit_41 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH4 : (i >= 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (31 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 31) ”
.

Definition p124_valid_date_safety_wit_42 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH4 : (i >= 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_43 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 31)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (i >= 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_44 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (i >= 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (31 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 31) ”
.

Definition p124_valid_date_safety_wit_45 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (i >= 10)) (PreH7 : (n = 10)) (PreH8 : (len = 10)) (PreH9 : ((Zlength (l)) = 10)) (PreH10 : (problem_124_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= 10)) (PreH15 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p124_valid_date_safety_wit_46 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition p124_valid_date_safety_wit_47 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (9 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 9) ”
.

Definition p124_valid_date_safety_wit_48 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (i >= 10)) (PreH10 : (n = 10)) (PreH11 : (len = 10)) (PreH12 : ((Zlength (l)) = 10)) (PreH13 : (problem_124_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= 10)) (PreH18 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (11 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 11) ”
.

Definition p124_valid_date_safety_wit_49 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (i >= 10)) (PreH11 : (n = 10)) (PreH12 : (len = 10)) (PreH13 : ((Zlength (l)) = 10)) (PreH14 : (problem_124_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= 10)) (PreH19 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p124_valid_date_safety_wit_50 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH11 : (i >= 10)) (PreH12 : (n = 10)) (PreH13 : (len = 10)) (PreH14 : ((Zlength (l)) = 10)) (PreH15 : (problem_124_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= 10)) (PreH20 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_51 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 9)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (i >= 10)) (PreH10 : (n = 10)) (PreH11 : (len = 10)) (PreH12 : ((Zlength (l)) = 10)) (PreH13 : (problem_124_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= 10)) (PreH18 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_52 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 4)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_53 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 6)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_54 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 11)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (i >= 10)) (PreH11 : (n = 10)) (PreH12 : (len = 10)) (PreH13 : ((Zlength (l)) = 10)) (PreH14 : (problem_124_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= 10)) (PreH19 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_55 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (i >= 10)) (PreH7 : (n = 10)) (PreH8 : (len = 10)) (PreH9 : ((Zlength (l)) = 10)) (PreH10 : (problem_124_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= 10)) (PreH15 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (30 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 30) ”
.

Definition p124_valid_date_safety_wit_56 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH11 : (i >= 10)) (PreH12 : (n = 10)) (PreH13 : (len = 10)) (PreH14 : ((Zlength (l)) = 10)) (PreH15 : (problem_124_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= 10)) (PreH20 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (30 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 30) ”
.

Definition p124_valid_date_safety_wit_57 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH9 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH11 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH12 : (i >= 10)) (PreH13 : (n = 10)) (PreH14 : (len = 10)) (PreH15 : ((Zlength (l)) = 10)) (PreH16 : (problem_124_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= 10)) (PreH21 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ False ”
.

Definition p124_valid_date_safety_wit_58 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p124_valid_date_safety_wit_59 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p124_valid_date_safety_wit_60 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH9 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH11 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH12 : (i >= 10)) (PreH13 : (n = 10)) (PreH14 : (len = 10)) (PreH15 : ((Zlength (l)) = 10)) (PreH16 : (problem_124_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= 10)) (PreH21 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p124_valid_date_safety_wit_61 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p124_valid_date_safety_wit_62 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "dd" ) )) # Int  |-> ((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "mm" ) )) # Int  |-> ((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p124_valid_date_entail_wit_1 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 10)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (retval = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 10) ” 
  &&  “ (date_prefix_valid 0 l ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 10)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (date_prefix_valid 0 l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 10)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (date_prefix_valid 0 l )
.

Definition p124_valid_date_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = 10)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_entail_wit_2_1 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 10) ” 
  &&  “ (date_prefix_valid (i + 1 ) l ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (date_prefix_valid (2 + 1 ) l ) ”
  &&  emp
).

Definition p124_valid_date_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (date_prefix_valid (2 + 1 ) l )
.

Definition p124_valid_date_entail_wit_2_2 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 10) ” 
  &&  “ (date_prefix_valid (i + 1 ) l ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (date_prefix_valid (5 + 1 ) l ) ”
  &&  emp
).

Definition p124_valid_date_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (date_prefix_valid (5 + 1 ) l )
.

Definition p124_valid_date_entail_wit_2_3 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 10) ” 
  &&  “ (date_prefix_valid (i + 1 ) l ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (date_prefix_valid (i + 1 ) l ) ”
  &&  emp
).

Definition p124_valid_date_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <= 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (date_prefix_valid (i + 1 ) l )
.

Definition p124_valid_date_return_wit_1 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH9 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH11 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH12 : (i >= 10)) (PreH13 : (n = 10)) (PreH14 : (len = 10)) (PreH15 : ((Zlength (l)) = 10)) (PreH16 : (problem_124_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= 10)) (PreH21 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 1 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH9 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH11 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH12 : (i >= 10)) (PreH13 : (n = 10)) (PreH14 : (len = 10)) (PreH15 : ((Zlength (l)) = 10)) (PreH16 : (problem_124_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= 10)) (PreH21 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH9 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH11 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH12 : (i >= 10)) (PreH13 : (n = 10)) (PreH14 : (len = 10)) (PreH15 : ((Zlength (l)) = 10)) (PreH16 : (problem_124_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= 10)) (PreH21 : (date_prefix_valid i l )) ,
  (problem_124_spec l 1 )
.

Definition p124_valid_date_return_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH9 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH11 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH12 : (i >= 10)) (PreH13 : (n = 10)) (PreH14 : (len = 10)) (PreH15 : ((Zlength (l)) = 10)) (PreH16 : (problem_124_pre l )) (PreH17 : (ascii_range l )) (PreH18 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH19 : (0 <= i)) (PreH20 : (i <= 10)) (PreH21 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_2 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 1 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  (problem_124_spec l 1 )
.

Definition p124_valid_date_return_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 30)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_3 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 1 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (problem_124_spec l 1 )
.

Definition p124_valid_date_return_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_4 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_4_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 30)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_5 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH11 : (i >= 10)) (PreH12 : (n = 10)) (PreH13 : (len = 10)) (PreH14 : ((Zlength (l)) = 10)) (PreH15 : (problem_124_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= 10)) (PreH20 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH11 : (i >= 10)) (PreH12 : (n = 10)) (PreH13 : (len = 10)) (PreH14 : ((Zlength (l)) = 10)) (PreH15 : (problem_124_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= 10)) (PreH20 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH11 : (i >= 10)) (PreH12 : (n = 10)) (PreH13 : (len = 10)) (PreH14 : ((Zlength (l)) = 10)) (PreH15 : (problem_124_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= 10)) (PreH20 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_5_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 2)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 11)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH8 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH10 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH11 : (i >= 10)) (PreH12 : (n = 10)) (PreH13 : (len = 10)) (PreH14 : ((Zlength (l)) = 10)) (PreH15 : (problem_124_pre l )) (PreH16 : (ascii_range l )) (PreH17 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH18 : (0 <= i)) (PreH19 : (i <= 10)) (PreH20 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_6 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 9)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (i >= 10)) (PreH10 : (n = 10)) (PreH11 : (len = 10)) (PreH12 : ((Zlength (l)) = 10)) (PreH13 : (problem_124_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= 10)) (PreH18 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 9)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (i >= 10)) (PreH10 : (n = 10)) (PreH11 : (len = 10)) (PreH12 : ((Zlength (l)) = 10)) (PreH13 : (problem_124_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= 10)) (PreH18 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 9)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (i >= 10)) (PreH10 : (n = 10)) (PreH11 : (len = 10)) (PreH12 : ((Zlength (l)) = 10)) (PreH13 : (problem_124_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= 10)) (PreH18 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_6_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 9)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH9 : (i >= 10)) (PreH10 : (n = 10)) (PreH11 : (len = 10)) (PreH12 : ((Zlength (l)) = 10)) (PreH13 : (problem_124_pre l )) (PreH14 : (ascii_range l )) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH16 : (0 <= i)) (PreH17 : (i <= 10)) (PreH18 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_7 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 4)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 4)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 4)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_7_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 4)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH7 : (i >= 10)) (PreH8 : (n = 10)) (PreH9 : (len = 10)) (PreH10 : ((Zlength (l)) = 10)) (PreH11 : (problem_124_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= 10)) (PreH16 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_8 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 6)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 6)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_8_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 6)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_8_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 6)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH3 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH4 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH6 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH7 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (i >= 10)) (PreH9 : (n = 10)) (PreH10 : (len = 10)) (PreH11 : ((Zlength (l)) = 10)) (PreH12 : (problem_124_pre l )) (PreH13 : (ascii_range l )) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH15 : (0 <= i)) (PreH16 : (i <= 10)) (PreH17 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_9 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 11)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (i >= 10)) (PreH11 : (n = 10)) (PreH12 : (len = 10)) (PreH13 : ((Zlength (l)) = 10)) (PreH14 : (problem_124_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= 10)) (PreH19 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 11)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (i >= 10)) (PreH11 : (n = 10)) (PreH12 : (len = 10)) (PreH13 : ((Zlength (l)) = 10)) (PreH14 : (problem_124_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= 10)) (PreH19 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_9_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 11)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (i >= 10)) (PreH11 : (n = 10)) (PreH12 : (len = 10)) (PreH13 : ((Zlength (l)) = 10)) (PreH14 : (problem_124_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= 10)) (PreH19 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_9_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 11)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 9)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 6)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <> 4)) (PreH5 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = 31)) (PreH6 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 31)) (PreH7 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH8 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH9 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH10 : (i >= 10)) (PreH11 : (n = 10)) (PreH12 : (len = 10)) (PreH13 : ((Zlength (l)) = 10)) (PreH14 : (problem_124_pre l )) (PreH15 : (ascii_range l )) (PreH16 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH17 : (0 <= i)) (PreH18 : (i <= 10)) (PreH19 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_10 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH4 : (i >= 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH4 : (i >= 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_10_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH4 : (i >= 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_10_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH4 : (i >= 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_11 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 31)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (i >= 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 31)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (i >= 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_11_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 31)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (i >= 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_11_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 31)) (PreH2 : (((((Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= 12)) (PreH4 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH5 : (i >= 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_12 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (i >= 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (i >= 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_12_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (i >= 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_12_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) < 1)) (PreH2 : (i >= 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_13 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 12)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (i >= 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 12)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (i >= 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_13_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 12)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (i >= 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_13_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) > 12)) (PreH2 : (((((Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) * 10 ) + ((Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0) - 48 ) ) >= 1)) (PreH3 : (i >= 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_14 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 48)) (PreH2 : (i <> 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 48)) (PreH2 : (i <> 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_14_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 48)) (PreH2 : (i <> 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_14_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) < 48)) (PreH2 : (i <> 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_15 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_15_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_15_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) > 57)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH3 : (i <> 5)) (PreH4 : (i <> 2)) (PreH5 : (i < 10)) (PreH6 : (n = 10)) (PreH7 : (len = 10)) (PreH8 : ((Zlength (l)) = 10)) (PreH9 : (problem_124_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= 10)) (PreH14 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_16 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_16_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_16_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_17 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_17_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_17_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 45)) (PreH2 : (i = 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_return_wit_18 := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 10)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_124_spec l 0 ) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 10)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_124_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p124_valid_date_return_wit_18_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 10)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_124_spec l 0 )
.

Definition p124_valid_date_return_wit_18_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval <> 10)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p124_valid_date_partial_solve_wit_1_pure := 
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_124_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (date_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p124_valid_date_partial_solve_wit_1_pure_split_goal_1 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "date" ) )) # Ptr  |-> date_pre)
  **  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p124_valid_date_partial_solve_wit_1_aux := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_124_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p124_valid_date_partial_solve_wit_1 := p124_valid_date_partial_solve_wit_1_pure -> p124_valid_date_partial_solve_wit_1_aux.

Definition p124_valid_date_partial_solve_wit_2 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i = 2)) (PreH2 : (i < 10)) (PreH3 : (n = 10)) (PreH4 : (len = 10)) (PreH5 : ((Zlength (l)) = 10)) (PreH6 : (problem_124_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= 10)) (PreH11 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i = 2) ” 
  &&  “ (i < 10) ” 
  &&  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (date_prefix_valid i l ) ”
  &&  (((date_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i date_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p124_valid_date_partial_solve_wit_3 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i = 5)) (PreH2 : (i <> 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i = 5) ” 
  &&  “ (i <> 2) ” 
  &&  “ (i < 10) ” 
  &&  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (date_prefix_valid i l ) ”
  &&  (((date_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i date_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p124_valid_date_partial_solve_wit_4 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i <> 5)) (PreH2 : (i <> 2)) (PreH3 : (i < 10)) (PreH4 : (n = 10)) (PreH5 : (len = 10)) (PreH6 : ((Zlength (l)) = 10)) (PreH7 : (problem_124_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= 10)) (PreH12 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i <> 5) ” 
  &&  “ (i <> 2) ” 
  &&  “ (i < 10) ” 
  &&  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (date_prefix_valid i l ) ”
  &&  (((date_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i date_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p124_valid_date_partial_solve_wit_5 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48)) (PreH2 : (i <> 5)) (PreH3 : (i <> 2)) (PreH4 : (i < 10)) (PreH5 : (n = 10)) (PreH6 : (len = 10)) (PreH7 : ((Zlength (l)) = 10)) (PreH8 : (problem_124_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= 10)) (PreH13 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) >= 48) ” 
  &&  “ (i <> 5) ” 
  &&  “ (i <> 2) ” 
  &&  “ (i < 10) ” 
  &&  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (date_prefix_valid i l ) ”
  &&  (((date_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i date_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p124_valid_date_partial_solve_wit_6 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= 10) ” 
  &&  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (date_prefix_valid i l ) ”
  &&  (((date_pre + (0 * sizeof(CHAR)))) # Char  |-> (Znth 0 (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i date_pre 0 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p124_valid_date_partial_solve_wit_7 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= 10) ” 
  &&  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (date_prefix_valid i l ) ”
  &&  (((date_pre + (1 * sizeof(CHAR)))) # Char  |-> (Znth 1 (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i date_pre 1 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p124_valid_date_partial_solve_wit_8 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= 10) ” 
  &&  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (date_prefix_valid i l ) ”
  &&  (((date_pre + (3 * sizeof(CHAR)))) # Char  |-> (Znth 3 (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i date_pre 3 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p124_valid_date_partial_solve_wit_9 := 
forall (date_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (n: Z) (PreH1 : (i >= 10)) (PreH2 : (n = 10)) (PreH3 : (len = 10)) (PreH4 : ((Zlength (l)) = 10)) (PreH5 : (problem_124_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= 10)) (PreH10 : (date_prefix_valid i l )) ,
  (CharArray.full date_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i >= 10) ” 
  &&  “ (n = 10) ” 
  &&  “ (len = 10) ” 
  &&  “ ((Zlength (l)) = 10) ” 
  &&  “ (problem_124_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 10) ” 
  &&  “ (date_prefix_valid i l ) ”
  &&  (((date_pre + (4 * sizeof(CHAR)))) # Char  |-> (Znth 4 (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i date_pre 4 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p124_valid_date_safety_wit_1 : p124_valid_date_safety_wit_1.
Axiom proof_of_p124_valid_date_safety_wit_2 : p124_valid_date_safety_wit_2.
Axiom proof_of_p124_valid_date_safety_wit_3 : p124_valid_date_safety_wit_3.
Axiom proof_of_p124_valid_date_safety_wit_4 : p124_valid_date_safety_wit_4.
Axiom proof_of_p124_valid_date_safety_wit_5 : p124_valid_date_safety_wit_5.
Axiom proof_of_p124_valid_date_safety_wit_6 : p124_valid_date_safety_wit_6.
Axiom proof_of_p124_valid_date_safety_wit_7 : p124_valid_date_safety_wit_7.
Axiom proof_of_p124_valid_date_safety_wit_8 : p124_valid_date_safety_wit_8.
Axiom proof_of_p124_valid_date_safety_wit_9 : p124_valid_date_safety_wit_9.
Axiom proof_of_p124_valid_date_safety_wit_10 : p124_valid_date_safety_wit_10.
Axiom proof_of_p124_valid_date_safety_wit_11 : p124_valid_date_safety_wit_11.
Axiom proof_of_p124_valid_date_safety_wit_12 : p124_valid_date_safety_wit_12.
Axiom proof_of_p124_valid_date_safety_wit_13 : p124_valid_date_safety_wit_13.
Axiom proof_of_p124_valid_date_safety_wit_14 : p124_valid_date_safety_wit_14.
Axiom proof_of_p124_valid_date_safety_wit_15 : p124_valid_date_safety_wit_15.
Axiom proof_of_p124_valid_date_safety_wit_16 : p124_valid_date_safety_wit_16.
Axiom proof_of_p124_valid_date_safety_wit_17 : p124_valid_date_safety_wit_17.
Axiom proof_of_p124_valid_date_safety_wit_18 : p124_valid_date_safety_wit_18.
Axiom proof_of_p124_valid_date_safety_wit_19 : p124_valid_date_safety_wit_19.
Axiom proof_of_p124_valid_date_safety_wit_20 : p124_valid_date_safety_wit_20.
Axiom proof_of_p124_valid_date_safety_wit_21 : p124_valid_date_safety_wit_21.
Axiom proof_of_p124_valid_date_safety_wit_22 : p124_valid_date_safety_wit_22.
Axiom proof_of_p124_valid_date_safety_wit_23 : p124_valid_date_safety_wit_23.
Axiom proof_of_p124_valid_date_safety_wit_24 : p124_valid_date_safety_wit_24.
Axiom proof_of_p124_valid_date_safety_wit_25 : p124_valid_date_safety_wit_25.
Axiom proof_of_p124_valid_date_safety_wit_26 : p124_valid_date_safety_wit_26.
Axiom proof_of_p124_valid_date_safety_wit_27 : p124_valid_date_safety_wit_27.
Axiom proof_of_p124_valid_date_safety_wit_28 : p124_valid_date_safety_wit_28.
Axiom proof_of_p124_valid_date_safety_wit_29 : p124_valid_date_safety_wit_29.
Axiom proof_of_p124_valid_date_safety_wit_30 : p124_valid_date_safety_wit_30.
Axiom proof_of_p124_valid_date_safety_wit_31 : p124_valid_date_safety_wit_31.
Axiom proof_of_p124_valid_date_safety_wit_32 : p124_valid_date_safety_wit_32.
Axiom proof_of_p124_valid_date_safety_wit_33 : p124_valid_date_safety_wit_33.
Axiom proof_of_p124_valid_date_safety_wit_34 : p124_valid_date_safety_wit_34.
Axiom proof_of_p124_valid_date_safety_wit_35 : p124_valid_date_safety_wit_35.
Axiom proof_of_p124_valid_date_safety_wit_36 : p124_valid_date_safety_wit_36.
Axiom proof_of_p124_valid_date_safety_wit_37 : p124_valid_date_safety_wit_37.
Axiom proof_of_p124_valid_date_safety_wit_38 : p124_valid_date_safety_wit_38.
Axiom proof_of_p124_valid_date_safety_wit_39 : p124_valid_date_safety_wit_39.
Axiom proof_of_p124_valid_date_safety_wit_40 : p124_valid_date_safety_wit_40.
Axiom proof_of_p124_valid_date_safety_wit_41 : p124_valid_date_safety_wit_41.
Axiom proof_of_p124_valid_date_safety_wit_42 : p124_valid_date_safety_wit_42.
Axiom proof_of_p124_valid_date_safety_wit_43 : p124_valid_date_safety_wit_43.
Axiom proof_of_p124_valid_date_safety_wit_44 : p124_valid_date_safety_wit_44.
Axiom proof_of_p124_valid_date_safety_wit_45 : p124_valid_date_safety_wit_45.
Axiom proof_of_p124_valid_date_safety_wit_46 : p124_valid_date_safety_wit_46.
Axiom proof_of_p124_valid_date_safety_wit_47 : p124_valid_date_safety_wit_47.
Axiom proof_of_p124_valid_date_safety_wit_48 : p124_valid_date_safety_wit_48.
Axiom proof_of_p124_valid_date_safety_wit_49 : p124_valid_date_safety_wit_49.
Axiom proof_of_p124_valid_date_safety_wit_50 : p124_valid_date_safety_wit_50.
Axiom proof_of_p124_valid_date_safety_wit_51 : p124_valid_date_safety_wit_51.
Axiom proof_of_p124_valid_date_safety_wit_52 : p124_valid_date_safety_wit_52.
Axiom proof_of_p124_valid_date_safety_wit_53 : p124_valid_date_safety_wit_53.
Axiom proof_of_p124_valid_date_safety_wit_54 : p124_valid_date_safety_wit_54.
Axiom proof_of_p124_valid_date_safety_wit_55 : p124_valid_date_safety_wit_55.
Axiom proof_of_p124_valid_date_safety_wit_56 : p124_valid_date_safety_wit_56.
Axiom proof_of_p124_valid_date_safety_wit_57 : p124_valid_date_safety_wit_57.
Axiom proof_of_p124_valid_date_safety_wit_58 : p124_valid_date_safety_wit_58.
Axiom proof_of_p124_valid_date_safety_wit_59 : p124_valid_date_safety_wit_59.
Axiom proof_of_p124_valid_date_safety_wit_60 : p124_valid_date_safety_wit_60.
Axiom proof_of_p124_valid_date_safety_wit_61 : p124_valid_date_safety_wit_61.
Axiom proof_of_p124_valid_date_safety_wit_62 : p124_valid_date_safety_wit_62.
Axiom proof_of_p124_valid_date_entail_wit_1 : p124_valid_date_entail_wit_1.
Axiom proof_of_p124_valid_date_entail_wit_2_1 : p124_valid_date_entail_wit_2_1.
Axiom proof_of_p124_valid_date_entail_wit_2_2 : p124_valid_date_entail_wit_2_2.
Axiom proof_of_p124_valid_date_entail_wit_2_3 : p124_valid_date_entail_wit_2_3.
Axiom proof_of_p124_valid_date_return_wit_1 : p124_valid_date_return_wit_1.
Axiom proof_of_p124_valid_date_return_wit_2 : p124_valid_date_return_wit_2.
Axiom proof_of_p124_valid_date_return_wit_3 : p124_valid_date_return_wit_3.
Axiom proof_of_p124_valid_date_return_wit_4 : p124_valid_date_return_wit_4.
Axiom proof_of_p124_valid_date_return_wit_5 : p124_valid_date_return_wit_5.
Axiom proof_of_p124_valid_date_return_wit_6 : p124_valid_date_return_wit_6.
Axiom proof_of_p124_valid_date_return_wit_7 : p124_valid_date_return_wit_7.
Axiom proof_of_p124_valid_date_return_wit_8 : p124_valid_date_return_wit_8.
Axiom proof_of_p124_valid_date_return_wit_9 : p124_valid_date_return_wit_9.
Axiom proof_of_p124_valid_date_return_wit_10 : p124_valid_date_return_wit_10.
Axiom proof_of_p124_valid_date_return_wit_11 : p124_valid_date_return_wit_11.
Axiom proof_of_p124_valid_date_return_wit_12 : p124_valid_date_return_wit_12.
Axiom proof_of_p124_valid_date_return_wit_13 : p124_valid_date_return_wit_13.
Axiom proof_of_p124_valid_date_return_wit_14 : p124_valid_date_return_wit_14.
Axiom proof_of_p124_valid_date_return_wit_15 : p124_valid_date_return_wit_15.
Axiom proof_of_p124_valid_date_return_wit_16 : p124_valid_date_return_wit_16.
Axiom proof_of_p124_valid_date_return_wit_17 : p124_valid_date_return_wit_17.
Axiom proof_of_p124_valid_date_return_wit_18 : p124_valid_date_return_wit_18.
Axiom proof_of_p124_valid_date_partial_solve_wit_1_pure : p124_valid_date_partial_solve_wit_1_pure.
Axiom proof_of_p124_valid_date_partial_solve_wit_1 : p124_valid_date_partial_solve_wit_1.
Axiom proof_of_p124_valid_date_partial_solve_wit_2 : p124_valid_date_partial_solve_wit_2.
Axiom proof_of_p124_valid_date_partial_solve_wit_3 : p124_valid_date_partial_solve_wit_3.
Axiom proof_of_p124_valid_date_partial_solve_wit_4 : p124_valid_date_partial_solve_wit_4.
Axiom proof_of_p124_valid_date_partial_solve_wit_5 : p124_valid_date_partial_solve_wit_5.
Axiom proof_of_p124_valid_date_partial_solve_wit_6 : p124_valid_date_partial_solve_wit_6.
Axiom proof_of_p124_valid_date_partial_solve_wit_7 : p124_valid_date_partial_solve_wit_7.
Axiom proof_of_p124_valid_date_partial_solve_wit_8 : p124_valid_date_partial_solve_wit_8.
Axiom proof_of_p124_valid_date_partial_solve_wit_9 : p124_valid_date_partial_solve_wit_9.

End VC_Correct.
