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
Require Import p126_is_sorted.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.

(*----- Function p126_is_sorted -----*)

Definition p126_is_sorted_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (lv)))) (PreH4 : (problem_126_pre lv )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p126_is_sorted_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (1 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (lv)))) (PreH5 : (problem_126_pre lv )) (PreH6 : (1 <= i)) (PreH7 : (i <= lst_size_pre)) (PreH8 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p126_is_sorted_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (1 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (lv)))) (PreH5 : (problem_126_pre lv )) (PreH6 : (1 <= i)) (PreH7 : (i <= lst_size_pre)) (PreH8 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p126_is_sorted_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) < (Znth (i - 1 ) lv 0))) (PreH2 : (i < lst_size_pre)) (PreH3 : (1 <= lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (lv)))) (PreH6 : (problem_126_pre lv )) (PreH7 : (1 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p126_is_sorted_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH2 : (i < lst_size_pre)) (PreH3 : (1 <= lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (lv)))) (PreH6 : (problem_126_pre lv )) (PreH7 : (1 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p126_is_sorted_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i >= 2)) (PreH2 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH3 : (i < lst_size_pre)) (PreH4 : (1 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (lv)))) (PreH7 : (problem_126_pre lv )) (PreH8 : (1 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition p126_is_sorted_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i >= 2)) (PreH2 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH3 : (i < lst_size_pre)) (PreH4 : (1 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (lv)))) (PreH7 : (problem_126_pre lv )) (PreH8 : (1 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p126_is_sorted_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH2 : (i >= 2)) (PreH3 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH4 : (i < lst_size_pre)) (PreH5 : (1 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (lv)))) (PreH8 : (problem_126_pre lv )) (PreH9 : (1 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i - 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i - 2 )) ”
.

Definition p126_is_sorted_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH2 : (i >= 2)) (PreH3 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH4 : (i < lst_size_pre)) (PreH5 : (1 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (lv)))) (PreH8 : (problem_126_pre lv )) (PreH9 : (1 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p126_is_sorted_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) = (Znth (i - 2 ) lv 0))) (PreH2 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH3 : (i >= 2)) (PreH4 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH5 : (i < lst_size_pre)) (PreH6 : (1 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (lv)))) (PreH9 : (problem_126_pre lv )) (PreH10 : (1 <= i)) (PreH11 : (i <= lst_size_pre)) (PreH12 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p126_is_sorted_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) <> (Znth (i - 1 ) lv 0))) (PreH2 : (i >= 2)) (PreH3 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH4 : (i < lst_size_pre)) (PreH5 : (1 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (lv)))) (PreH8 : (problem_126_pre lv )) (PreH9 : (1 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p126_is_sorted_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i < 2)) (PreH2 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH3 : (i < lst_size_pre)) (PreH4 : (1 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (lv)))) (PreH7 : (problem_126_pre lv )) (PreH8 : (1 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p126_is_sorted_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) <> (Znth (i - 2 ) lv 0))) (PreH2 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH3 : (i >= 2)) (PreH4 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH5 : (i < lst_size_pre)) (PreH6 : (1 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (lv)))) (PreH9 : (problem_126_pre lv )) (PreH10 : (1 <= i)) (PreH11 : (i <= lst_size_pre)) (PreH12 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p126_is_sorted_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (1 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (lv)))) (PreH5 : (problem_126_pre lv )) (PreH6 : (1 <= i)) (PreH7 : (i <= lst_size_pre)) (PreH8 : (sorted_no_triple_prefix i lv )) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p126_is_sorted_entail_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (lv)))) (PreH4 : (problem_126_pre lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (1 <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix 1 lv ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
) \/
(
forall (lst_size_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (lv)))) (PreH4 : (problem_126_pre lv )) ,
  TT && emp 
|--
  “ (sorted_no_triple_prefix 1 lv ) ”
  &&  emp
).

Definition p126_is_sorted_entail_wit_1_split_goal_1 := 
forall (lst_size_pre: Z) (lv: (@list Z)) (PreH1 : (1 <= lst_size_pre)) (PreH2 : (lst_size_pre < INT_MAX)) (PreH3 : (lst_size_pre = (Zlength (lv)))) (PreH4 : (problem_126_pre lv )) ,
  (sorted_no_triple_prefix 1 lv )
.

Definition p126_is_sorted_entail_wit_2_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) <> (Znth (i - 1 ) lv 0))) (PreH2 : (i >= 2)) (PreH3 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH4 : (i < lst_size_pre)) (PreH5 : (1 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (lv)))) (PreH8 : (problem_126_pre lv )) (PreH9 : (1 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix (i + 1 ) lv ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
) \/
(
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) <> (Znth (i - 1 ) lv 0))) (PreH2 : (i >= 2)) (PreH3 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH4 : (i < lst_size_pre)) (PreH5 : (1 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (lv)))) (PreH8 : (problem_126_pre lv )) (PreH9 : (1 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (sorted_no_triple_prefix i lv )) ,
  TT && emp 
|--
  “ (sorted_no_triple_prefix (i + 1 ) lv ) ”
  &&  emp
).

Definition p126_is_sorted_entail_wit_2_1_split_goal_1 := 
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) <> (Znth (i - 1 ) lv 0))) (PreH2 : (i >= 2)) (PreH3 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH4 : (i < lst_size_pre)) (PreH5 : (1 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (lv)))) (PreH8 : (problem_126_pre lv )) (PreH9 : (1 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (sorted_no_triple_prefix i lv )) ,
  (sorted_no_triple_prefix (i + 1 ) lv )
.

Definition p126_is_sorted_entail_wit_2_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i < 2)) (PreH2 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH3 : (i < lst_size_pre)) (PreH4 : (1 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (lv)))) (PreH7 : (problem_126_pre lv )) (PreH8 : (1 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix (i + 1 ) lv ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
) \/
(
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i < 2)) (PreH2 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH3 : (i < lst_size_pre)) (PreH4 : (1 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (lv)))) (PreH7 : (problem_126_pre lv )) (PreH8 : (1 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (sorted_no_triple_prefix i lv )) ,
  TT && emp 
|--
  “ (sorted_no_triple_prefix (i + 1 ) lv ) ”
  &&  emp
).

Definition p126_is_sorted_entail_wit_2_2_split_goal_1 := 
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i < 2)) (PreH2 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH3 : (i < lst_size_pre)) (PreH4 : (1 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (lv)))) (PreH7 : (problem_126_pre lv )) (PreH8 : (1 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (sorted_no_triple_prefix i lv )) ,
  (sorted_no_triple_prefix (i + 1 ) lv )
.

Definition p126_is_sorted_entail_wit_2_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) <> (Znth (i - 2 ) lv 0))) (PreH2 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH3 : (i >= 2)) (PreH4 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH5 : (i < lst_size_pre)) (PreH6 : (1 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (lv)))) (PreH9 : (problem_126_pre lv )) (PreH10 : (1 <= i)) (PreH11 : (i <= lst_size_pre)) (PreH12 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix (i + 1 ) lv ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
) \/
(
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) <> (Znth (i - 2 ) lv 0))) (PreH2 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH3 : (i >= 2)) (PreH4 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH5 : (i < lst_size_pre)) (PreH6 : (1 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (lv)))) (PreH9 : (problem_126_pre lv )) (PreH10 : (1 <= i)) (PreH11 : (i <= lst_size_pre)) (PreH12 : (sorted_no_triple_prefix i lv )) ,
  TT && emp 
|--
  “ (sorted_no_triple_prefix (i + 1 ) lv ) ”
  &&  emp
).

Definition p126_is_sorted_entail_wit_2_3_split_goal_1 := 
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) <> (Znth (i - 2 ) lv 0))) (PreH2 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH3 : (i >= 2)) (PreH4 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH5 : (i < lst_size_pre)) (PreH6 : (1 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (lv)))) (PreH9 : (problem_126_pre lv )) (PreH10 : (1 <= i)) (PreH11 : (i <= lst_size_pre)) (PreH12 : (sorted_no_triple_prefix i lv )) ,
  (sorted_no_triple_prefix (i + 1 ) lv )
.

Definition p126_is_sorted_return_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (1 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (lv)))) (PreH5 : (problem_126_pre lv )) (PreH6 : (1 <= i)) (PreH7 : (i <= lst_size_pre)) (PreH8 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (1 <> 0) ” 
  &&  “ (problem_126_spec lv true ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
) \/
(
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (1 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (lv)))) (PreH5 : (problem_126_pre lv )) (PreH6 : (1 <= i)) (PreH7 : (i <= lst_size_pre)) (PreH8 : (sorted_no_triple_prefix i lv )) ,
  TT && emp 
|--
  “ (problem_126_spec lv true ) ”
  &&  emp
).

Definition p126_is_sorted_return_wit_1_split_goal_1 := 
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (1 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (lv)))) (PreH5 : (problem_126_pre lv )) (PreH6 : (1 <= i)) (PreH7 : (i <= lst_size_pre)) (PreH8 : (sorted_no_triple_prefix i lv )) ,
  (problem_126_spec lv true )
.

Definition p126_is_sorted_return_wit_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) = (Znth (i - 2 ) lv 0))) (PreH2 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH3 : (i >= 2)) (PreH4 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH5 : (i < lst_size_pre)) (PreH6 : (1 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (lv)))) (PreH9 : (problem_126_pre lv )) (PreH10 : (1 <= i)) (PreH11 : (i <= lst_size_pre)) (PreH12 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (0 = 0) ” 
  &&  “ (problem_126_spec lv false ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
) \/
(
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) = (Znth (i - 2 ) lv 0))) (PreH2 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH3 : (i >= 2)) (PreH4 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH5 : (i < lst_size_pre)) (PreH6 : (1 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (lv)))) (PreH9 : (problem_126_pre lv )) (PreH10 : (1 <= i)) (PreH11 : (i <= lst_size_pre)) (PreH12 : (sorted_no_triple_prefix i lv )) ,
  TT && emp 
|--
  “ (problem_126_spec lv false ) ”
  &&  emp
).

Definition p126_is_sorted_return_wit_2_split_goal_1 := 
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) = (Znth (i - 2 ) lv 0))) (PreH2 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH3 : (i >= 2)) (PreH4 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH5 : (i < lst_size_pre)) (PreH6 : (1 <= lst_size_pre)) (PreH7 : (lst_size_pre < INT_MAX)) (PreH8 : (lst_size_pre = (Zlength (lv)))) (PreH9 : (problem_126_pre lv )) (PreH10 : (1 <= i)) (PreH11 : (i <= lst_size_pre)) (PreH12 : (sorted_no_triple_prefix i lv )) ,
  (problem_126_spec lv false )
.

Definition p126_is_sorted_return_wit_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) < (Znth (i - 1 ) lv 0))) (PreH2 : (i < lst_size_pre)) (PreH3 : (1 <= lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (lv)))) (PreH6 : (problem_126_pre lv )) (PreH7 : (1 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (0 = 0) ” 
  &&  “ (problem_126_spec lv false ) ”
  &&  (IntArray.full lst_pre lst_size_pre lv )
) \/
(
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) < (Znth (i - 1 ) lv 0))) (PreH2 : (i < lst_size_pre)) (PreH3 : (1 <= lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (lv)))) (PreH6 : (problem_126_pre lv )) (PreH7 : (1 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : (sorted_no_triple_prefix i lv )) ,
  TT && emp 
|--
  “ (problem_126_spec lv false ) ”
  &&  emp
).

Definition p126_is_sorted_return_wit_3_split_goal_1 := 
forall (lst_size_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) < (Znth (i - 1 ) lv 0))) (PreH2 : (i < lst_size_pre)) (PreH3 : (1 <= lst_size_pre)) (PreH4 : (lst_size_pre < INT_MAX)) (PreH5 : (lst_size_pre = (Zlength (lv)))) (PreH6 : (problem_126_pre lv )) (PreH7 : (1 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : (sorted_no_triple_prefix i lv )) ,
  (problem_126_spec lv false )
.

Definition p126_is_sorted_partial_solve_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (1 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (lv)))) (PreH5 : (problem_126_pre lv )) (PreH6 : (1 <= i)) (PreH7 : (i <= lst_size_pre)) (PreH8 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix i lv ) ”
  &&  (((lst_pre + (i * sizeof(INT)))) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p126_is_sorted_partial_solve_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (1 <= lst_size_pre)) (PreH3 : (lst_size_pre < INT_MAX)) (PreH4 : (lst_size_pre = (Zlength (lv)))) (PreH5 : (problem_126_pre lv )) (PreH6 : (1 <= i)) (PreH7 : (i <= lst_size_pre)) (PreH8 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (i < lst_size_pre) ” 
  &&  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix i lv ) ”
  &&  (((lst_pre + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) lv 0))
  **  (IntArray.missing_i lst_pre (i - 1 ) 0 lst_size_pre lv )
.

Definition p126_is_sorted_partial_solve_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i >= 2)) (PreH2 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH3 : (i < lst_size_pre)) (PreH4 : (1 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (lv)))) (PreH7 : (problem_126_pre lv )) (PreH8 : (1 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (i >= 2) ” 
  &&  “ ((Znth i lv 0) >= (Znth (i - 1 ) lv 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix i lv ) ”
  &&  (((lst_pre + (i * sizeof(INT)))) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p126_is_sorted_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : (i >= 2)) (PreH2 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH3 : (i < lst_size_pre)) (PreH4 : (1 <= lst_size_pre)) (PreH5 : (lst_size_pre < INT_MAX)) (PreH6 : (lst_size_pre = (Zlength (lv)))) (PreH7 : (problem_126_pre lv )) (PreH8 : (1 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ (i >= 2) ” 
  &&  “ ((Znth i lv 0) >= (Znth (i - 1 ) lv 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix i lv ) ”
  &&  (((lst_pre + ((i - 1 ) * sizeof(INT)))) # Int  |-> (Znth (i - 1 ) lv 0))
  **  (IntArray.missing_i lst_pre (i - 1 ) 0 lst_size_pre lv )
.

Definition p126_is_sorted_partial_solve_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH2 : (i >= 2)) (PreH3 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH4 : (i < lst_size_pre)) (PreH5 : (1 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (lv)))) (PreH8 : (problem_126_pre lv )) (PreH9 : (1 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ ((Znth i lv 0) = (Znth (i - 1 ) lv 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i lv 0) >= (Znth (i - 1 ) lv 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix i lv ) ”
  &&  (((lst_pre + (i * sizeof(INT)))) # Int  |-> (Znth i lv 0))
  **  (IntArray.missing_i lst_pre i 0 lst_size_pre lv )
.

Definition p126_is_sorted_partial_solve_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (lv: (@list Z)) (i: Z) (PreH1 : ((Znth i lv 0) = (Znth (i - 1 ) lv 0))) (PreH2 : (i >= 2)) (PreH3 : ((Znth i lv 0) >= (Znth (i - 1 ) lv 0))) (PreH4 : (i < lst_size_pre)) (PreH5 : (1 <= lst_size_pre)) (PreH6 : (lst_size_pre < INT_MAX)) (PreH7 : (lst_size_pre = (Zlength (lv)))) (PreH8 : (problem_126_pre lv )) (PreH9 : (1 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : (sorted_no_triple_prefix i lv )) ,
  (IntArray.full lst_pre lst_size_pre lv )
|--
  “ ((Znth i lv 0) = (Znth (i - 1 ) lv 0)) ” 
  &&  “ (i >= 2) ” 
  &&  “ ((Znth i lv 0) >= (Znth (i - 1 ) lv 0)) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (1 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (lst_size_pre = (Zlength (lv))) ” 
  &&  “ (problem_126_pre lv ) ” 
  &&  “ (1 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (sorted_no_triple_prefix i lv ) ”
  &&  (((lst_pre + ((i - 2 ) * sizeof(INT)))) # Int  |-> (Znth (i - 2 ) lv 0))
  **  (IntArray.missing_i lst_pre (i - 2 ) 0 lst_size_pre lv )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_p126_is_sorted_safety_wit_1 : p126_is_sorted_safety_wit_1.
Axiom proof_of_p126_is_sorted_safety_wit_2 : p126_is_sorted_safety_wit_2.
Axiom proof_of_p126_is_sorted_safety_wit_3 : p126_is_sorted_safety_wit_3.
Axiom proof_of_p126_is_sorted_safety_wit_4 : p126_is_sorted_safety_wit_4.
Axiom proof_of_p126_is_sorted_safety_wit_5 : p126_is_sorted_safety_wit_5.
Axiom proof_of_p126_is_sorted_safety_wit_6 : p126_is_sorted_safety_wit_6.
Axiom proof_of_p126_is_sorted_safety_wit_7 : p126_is_sorted_safety_wit_7.
Axiom proof_of_p126_is_sorted_safety_wit_8 : p126_is_sorted_safety_wit_8.
Axiom proof_of_p126_is_sorted_safety_wit_9 : p126_is_sorted_safety_wit_9.
Axiom proof_of_p126_is_sorted_safety_wit_10 : p126_is_sorted_safety_wit_10.
Axiom proof_of_p126_is_sorted_safety_wit_11 : p126_is_sorted_safety_wit_11.
Axiom proof_of_p126_is_sorted_safety_wit_12 : p126_is_sorted_safety_wit_12.
Axiom proof_of_p126_is_sorted_safety_wit_13 : p126_is_sorted_safety_wit_13.
Axiom proof_of_p126_is_sorted_safety_wit_14 : p126_is_sorted_safety_wit_14.
Axiom proof_of_p126_is_sorted_entail_wit_1 : p126_is_sorted_entail_wit_1.
Axiom proof_of_p126_is_sorted_entail_wit_2_1 : p126_is_sorted_entail_wit_2_1.
Axiom proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Axiom proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Axiom proof_of_p126_is_sorted_return_wit_1 : p126_is_sorted_return_wit_1.
Axiom proof_of_p126_is_sorted_return_wit_2 : p126_is_sorted_return_wit_2.
Axiom proof_of_p126_is_sorted_return_wit_3 : p126_is_sorted_return_wit_3.
Axiom proof_of_p126_is_sorted_partial_solve_wit_1 : p126_is_sorted_partial_solve_wit_1.
Axiom proof_of_p126_is_sorted_partial_solve_wit_2 : p126_is_sorted_partial_solve_wit_2.
Axiom proof_of_p126_is_sorted_partial_solve_wit_3 : p126_is_sorted_partial_solve_wit_3.
Axiom proof_of_p126_is_sorted_partial_solve_wit_4 : p126_is_sorted_partial_solve_wit_4.
Axiom proof_of_p126_is_sorted_partial_solve_wit_5 : p126_is_sorted_partial_solve_wit_5.
Axiom proof_of_p126_is_sorted_partial_solve_wit_6 : p126_is_sorted_partial_solve_wit_6.

End VC_Correct.
