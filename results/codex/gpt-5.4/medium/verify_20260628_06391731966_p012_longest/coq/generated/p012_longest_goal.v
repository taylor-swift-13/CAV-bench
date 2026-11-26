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
  ((( &( "cur" ) )) # Ptr  |->_)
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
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

Definition longest_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (cur_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : (i = 0)) (PreH11 : (cur_v = 0)) (PreH12 : (len_v = 0)) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ False ”
.

Definition longest_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len_v: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (longest_prefix_z_12 rows (i + 1 ) best_idx best )) (PreH9 : (0 <= len_v)) (PreH10 : (len_v < INT_MAX)) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_entail_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (“ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (“ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ” 
  &&  “ (0 < 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition longest_entail_wit_2_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : (0 < i)) (PreH11 : (0 <= len_v)) (PreH12 : (len_v < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) (PreH11 : (0 < i)) (PreH12 : (0 <= len_v)) (PreH13 : (len_v < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition longest_entail_wit_2_1_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) (PreH11 : (0 < i)) (PreH12 : (0 <= len_v)) (PreH13 : (len_v < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition longest_entail_wit_2_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (cur_v: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : (i = 0)) (PreH11 : (cur_v = 0)) (PreH12 : (len_v = 0)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (cur_v: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) (PreH11 : (i = 0)) (PreH12 : (cur_v = 0)) (PreH13 : (len_v = 0)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition longest_entail_wit_2_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (cur_v: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i <= strings_size_pre)) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) (PreH11 : (i = 0)) (PreH12 : (cur_v = 0)) (PreH13 : (len_v = 0)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition longest_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition longest_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition longest_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) ,
  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition longest_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition longest_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < strings_size_pre)) (PreH9 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition longest_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < strings_size_pre)) (PreH9 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition longest_entail_wit_6_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (len <= best)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < strings_size_pre)) (PreH9 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len <= best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (len < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_entail_wit_6_1_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len <= best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (len < INT_MAX) ”
.

Definition longest_entail_wit_6_1_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len <= best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= len) ”
.

Definition longest_entail_wit_6_1_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len <= best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
.

Definition longest_entail_wit_6_1_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len <= best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_entail_wit_6_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (len > best)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i < strings_size_pre)) (PreH9 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len > best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (len < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_entail_wit_6_2_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len > best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (len < INT_MAX) ”
.

Definition longest_entail_wit_6_2_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len > best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= len) ”
.

Definition longest_entail_wit_6_2_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len > best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ”
.

Definition longest_entail_wit_6_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (len > best)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (0 < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (0 <= i)) (PreH9 : (i < strings_size_pre)) (PreH10 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_entail_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len_v: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (longest_prefix_z_12 rows (i + 1 ) best_idx best )) (PreH9 : (0 <= len_v)) (PreH10 : (len_v < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (“ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (cur_v = 0) ” 
  &&  “ (len_v = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (“ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (0 <= len_v) ” 
  &&  “ (len_v < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition longest_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : (0 < i)) (PreH11 : (0 <= len_v)) (PreH12 : (len_v < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len_v) ” 
  &&  “ (len_v < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : (0 < i)) (PreH11 : (0 <= len_v)) (PreH12 : (len_v < INT_MAX)) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ”
  &&  emp
).

Definition longest_entail_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : (0 < i)) (PreH11 : (0 <= len_v)) (PreH12 : (len_v < INT_MAX)) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ”
.

Definition longest_entail_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : (0 < i)) (PreH11 : (0 <= len_v)) (PreH12 : (len_v < INT_MAX)) ,
  TT && emp 
|--
  “ (best_idx < strings_size_pre) ”
.

Definition longest_entail_wit_8_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : (0 < i)) (PreH11 : (0 <= len_v)) (PreH12 : (len_v < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= best_idx) ”
.

Definition longest_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len_v: Z) (best_idx_2: Z) (best: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx_2 rows __default__List_Z))))) (PreH2 : (0 < strings_size_pre)) (PreH3 : (0 <= best_idx_2)) (PreH4 : (best_idx_2 < strings_size_pre)) (PreH5 : (0 <= len_v)) (PreH6 : (len_v < INT_MAX)) (PreH7 : (rows_well_formed_12 rows strings_size_pre )) (PreH8 : (problem_12_pre_z rows )) (PreH9 : (longest_prefix_z_12 rows strings_size_pre best_idx_2 best )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len_v: Z) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (longest_prefix_z_12 rows i best_idx best )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len_v: Z) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (best <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (len_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (best >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= strings_size_pre)) (PreH13 : (strings_size_pre <= 100)) (PreH14 : (0 < strings_size_pre)) (PreH15 : (rows_well_formed_12 rows strings_size_pre )) (PreH16 : (problem_12_pre_z rows )) (PreH17 : (0 <= i)) (PreH18 : (i < strings_size_pre)) (PreH19 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition longest_partial_solve_wit_1_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len_v: Z) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (best <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (len_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (best >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= strings_size_pre)) (PreH13 : (strings_size_pre <= 100)) (PreH14 : (0 < strings_size_pre)) (PreH15 : (rows_well_formed_12 rows strings_size_pre )) (PreH16 : (problem_12_pre_z rows )) (PreH17 : (0 <= i)) (PreH18 : (i < strings_size_pre)) (PreH19 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition longest_partial_solve_wit_1_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len_v: Z) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (best_idx <= INT_MAX)) (PreH2 : (best <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (len_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (best >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= strings_size_pre)) (PreH13 : (strings_size_pre <= 100)) (PreH14 : (0 < strings_size_pre)) (PreH15 : (rows_well_formed_12 rows strings_size_pre )) (PreH16 : (problem_12_pre_z rows )) (PreH17 : (0 <= i)) (PreH18 : (i < strings_size_pre)) (PreH19 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition longest_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (0 < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ”
  &&  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition longest_partial_solve_wit_1 := longest_partial_solve_wit_1_pure -> longest_partial_solve_wit_1_aux.

Definition longest_partial_solve_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len_v: Z) (best_idx: Z) (best: Z)  __default__List_Z (PreH1 : (0 < strings_size_pre)) (PreH2 : (0 <= best_idx)) (PreH3 : (best_idx < strings_size_pre)) (PreH4 : (0 <= len_v)) (PreH5 : (len_v < INT_MAX)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (problem_12_pre_z rows )) (PreH8 : (longest_prefix_z_12 rows strings_size_pre best_idx best )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth best_idx rows __default__List_Z)))) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= len_v) ” 
  &&  “ (len_v < INT_MAX) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ”
  &&  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth best_idx rows __default__List_Z))) (Znth best_idx rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
.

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
Axiom proof_of_longest_safety_wit_11 : longest_safety_wit_11.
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
Axiom proof_of_longest_return_wit_1 : longest_return_wit_1.
Axiom proof_of_longest_return_wit_2 : longest_return_wit_2.
Axiom proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Axiom proof_of_longest_partial_solve_wit_1 : longest_partial_solve_wit_1.
Axiom proof_of_longest_partial_solve_wit_2 : longest_partial_solve_wit_2.

End VC_Correct.
