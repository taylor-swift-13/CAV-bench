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
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function longest -----*)

Definition longest_safety_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (problem_12_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre = 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition longest_safety_wit_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_safety_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition longest_safety_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_safety_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |-> (-1))
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_8 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> (-1))
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : (i = 0)) (PreH16 : (best = (-1))) (PreH17 : (best_idx = (-1))) (PreH18 : (len = 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ False ”
.

Definition longest_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 <= best)) (PreH6 : (best < INT_MAX)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx <= i)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows (i + 1 ) best_idx best )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_entail_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < INT_MAX) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < strings_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < INT_MAX) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < strings_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ” 
  &&  “ (0 < 0) ” 
  &&  “ (0 <= (-1)) ” 
  &&  “ ((-1) < 0) ” 
  &&  “ ((-1) = (row_len_z_12 ((Znth ((-1)) (rows) ((@nil Z)))))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition longest_entail_wit_2_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : (0 < i)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < i)) (PreH18 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (0 < i)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < i)) (PreH19 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition longest_entail_wit_2_1_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (0 < i)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < i)) (PreH19 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition longest_entail_wit_2_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : (i = 0)) (PreH16 : (best = (-1))) (PreH17 : (best_idx = (-1))) (PreH18 : (len = 0)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (i = 0)) (PreH17 : (best = (-1))) (PreH18 : (best_idx = (-1))) (PreH19 : (len = 0)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition longest_entail_wit_2_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (i = 0)) (PreH17 : (best = (-1))) (PreH18 : (best_idx = (-1))) (PreH19 : (len = 0)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition longest_entail_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : ((-1) <= best)) (PreH6 : (best < INT_MAX)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (problem_12_pre_z rows )) (PreH13 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition longest_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : ((-1) <= best)) (PreH6 : (best < INT_MAX)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (problem_12_pre_z rows )) (PreH13 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition longest_entail_wit_4_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition longest_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) ,
  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (best_idx: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition longest_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (best_idx: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition longest_entail_wit_5_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (best_idx: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (retval < INT_MAX) ”
.

Definition longest_entail_wit_5_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (best_idx: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition longest_entail_wit_6_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len <= best)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx <= i) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len <= best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ” 
  &&  “ (best_idx <= i) ” 
  &&  “ (0 <= best_idx) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_entail_wit_6_1_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len <= best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
.

Definition longest_entail_wit_6_1_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len <= best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (best_idx <= i) ”
.

Definition longest_entail_wit_6_1_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len <= best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= best_idx) ”
.

Definition longest_entail_wit_6_1_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len <= best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_entail_wit_6_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len > best)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= i) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len > best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_entail_wit_6_2_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len > best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ”
.

Definition longest_entail_wit_6_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len > best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_entail_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 <= best)) (PreH6 : (best < INT_MAX)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx <= i)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows (i + 1 ) best_idx best )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (best_idx = (-1)) ” 
  &&  “ (len = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < (i + 1 )) ” 
  &&  “ (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z)))))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition longest_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : (rows_well_formed_12 rows strings_size_pre )) (PreH13 : (problem_12_pre_z rows )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : (0 < i)) (PreH16 : (0 <= best_idx)) (PreH17 : (best_idx < i)) (PreH18 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (problem_12_spec_some_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (0 < i)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < i)) (PreH19 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
|--
  “ (problem_12_spec_some_z rows best_idx ) ” 
  &&  “ (0 <= best) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition longest_entail_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (0 < i)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < i)) (PreH19 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
|--
  “ (problem_12_spec_some_z rows best_idx ) ”
.

Definition longest_entail_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (0 < i)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < i)) (PreH19 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
|--
  “ (0 <= best) ”
.

Definition longest_entail_wit_8_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx rows __default__List_Z))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : ((-1) <= best)) (PreH8 : (best < INT_MAX)) (PreH9 : ((-1) <= best_idx)) (PreH10 : (best_idx < strings_size_pre)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : (0 < i)) (PreH17 : (0 <= best_idx)) (PreH18 : (best_idx < i)) (PreH19 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
.

Definition longest_entail_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best: Z) (len: Z) (best_idx: Z) (PreH1 : (0 < strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (0 <= best)) (PreH4 : (best < INT_MAX)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH10 : (problem_12_spec_some_z rows best_idx )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
|--
  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (problem_12_spec_some_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
.

Definition longest_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best: Z) (len: Z) (best_idx_2: Z) (PreH1 : (0 < strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (0 <= best)) (PreH4 : (best < INT_MAX)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= best_idx_2)) (PreH8 : (best_idx_2 < strings_size_pre)) (PreH9 : (best = (row_len_z_12 ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH10 : (problem_12_spec_some_z rows best_idx_2 )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx_2 row_ptr rows )
  **  (((strings_pre + (best_idx_2 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))) (Znth (best_idx_2) (rows) ((@nil Z))) )
|--
  (“ (strings_size_pre = 0) ” 
  &&  “ (row_ptr = 0) ” 
  &&  “ (problem_12_spec_none_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (EX (row_ptr_2: Z)  (best_idx: Z) ,
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (row_ptr = row_ptr_2) ” 
  &&  “ (problem_12_spec_some_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr_2 rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
.

Definition longest_return_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre = 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (“ (strings_size_pre = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (problem_12_spec_none_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (EX (row_ptr: Z)  (best_idx: Z) ,
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 = row_ptr) ” 
  &&  “ (problem_12_spec_some_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
.

Definition longest_partial_solve_wit_1_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : ((-1) <= best)) (PreH6 : (best < INT_MAX)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (problem_12_pre_z rows )) (PreH13 : (longest_prefix_z_12 rows i best_idx best )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (best <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len >= INT_MIN)) (PreH7 : (best_idx >= INT_MIN)) (PreH8 : (best >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i < strings_size_pre)) (PreH14 : (0 < strings_size_pre)) (PreH15 : (strings_size_pre <= 100)) (PreH16 : ((-1) <= best)) (PreH17 : (best < INT_MAX)) (PreH18 : ((-1) <= best_idx)) (PreH19 : (best_idx < strings_size_pre)) (PreH20 : (0 <= len)) (PreH21 : (len < INT_MAX)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) (PreH24 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition longest_partial_solve_wit_1_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (best <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len >= INT_MIN)) (PreH7 : (best_idx >= INT_MIN)) (PreH8 : (best >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i < strings_size_pre)) (PreH14 : (0 < strings_size_pre)) (PreH15 : (strings_size_pre <= 100)) (PreH16 : ((-1) <= best)) (PreH17 : (best < INT_MAX)) (PreH18 : ((-1) <= best_idx)) (PreH19 : (best_idx < strings_size_pre)) (PreH20 : (0 <= len)) (PreH21 : (len < INT_MAX)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) (PreH24 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition longest_partial_solve_wit_1_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (best <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len >= INT_MIN)) (PreH7 : (best_idx >= INT_MIN)) (PreH8 : (best >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i < strings_size_pre)) (PreH14 : (0 < strings_size_pre)) (PreH15 : (strings_size_pre <= 100)) (PreH16 : ((-1) <= best)) (PreH17 : (best < INT_MAX)) (PreH18 : ((-1) <= best_idx)) (PreH19 : (best_idx < strings_size_pre)) (PreH20 : (0 <= len)) (PreH21 : (len < INT_MAX)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) (PreH24 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition longest_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : ((-1) <= best)) (PreH6 : (best < INT_MAX)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (problem_12_pre_z rows )) (PreH13 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition longest_partial_solve_wit_1 := longest_partial_solve_wit_1_pure -> longest_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_longest_safety_wit_1 : longest_safety_wit_1.
Axiom proof_of_longest_safety_wit_2 : longest_safety_wit_2.
Axiom proof_of_longest_safety_wit_3 : longest_safety_wit_3.
Axiom proof_of_longest_safety_wit_4 : longest_safety_wit_4.
Axiom proof_of_longest_safety_wit_5 : longest_safety_wit_5.
Axiom proof_of_longest_safety_wit_6 : longest_safety_wit_6.
Axiom proof_of_longest_safety_wit_7 : longest_safety_wit_7.
Axiom proof_of_longest_safety_wit_8 : longest_safety_wit_8.
Axiom proof_of_longest_safety_wit_9 : longest_safety_wit_9.
Axiom proof_of_longest_safety_wit_10 : longest_safety_wit_10.
Axiom proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Axiom proof_of_longest_entail_wit_2_1 : longest_entail_wit_2_1.
Axiom proof_of_longest_entail_wit_2_2 : longest_entail_wit_2_2.
Axiom proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Axiom proof_of_longest_entail_wit_4 : longest_entail_wit_4.
Axiom proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Axiom proof_of_longest_entail_wit_6_1 : longest_entail_wit_6_1.
Axiom proof_of_longest_entail_wit_6_2 : longest_entail_wit_6_2.
Axiom proof_of_longest_entail_wit_7 : longest_entail_wit_7.
Axiom proof_of_longest_entail_wit_8 : longest_entail_wit_8.
Axiom proof_of_longest_entail_wit_9 : longest_entail_wit_9.
Axiom proof_of_longest_return_wit_1 : longest_return_wit_1.
Axiom proof_of_longest_return_wit_2 : longest_return_wit_2.
Axiom proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Axiom proof_of_longest_partial_solve_wit_1 : longest_partial_solve_wit_1.

End VC_Correct.
