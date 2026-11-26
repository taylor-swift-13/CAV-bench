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
  ((( &( "i" ) )) # Int  |->_)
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len > best)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : ((-1) <= best)) (PreH6 : ((-1) <= best_idx)) (PreH7 : (best_idx < strings_size_pre)) (PreH8 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> len)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len <= best)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : ((-1) <= best)) (PreH6 : ((-1) <= best_idx)) (PreH7 : (best_idx < strings_size_pre)) (PreH8 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_entail_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ”
  &&  emp
).

Definition longest_entail_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ”
.

Definition longest_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ ((-1) <= best) ”
  &&  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_entail_wit_2_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition longest_entail_wit_2_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition longest_entail_wit_2_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition longest_entail_wit_2_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (best_idx < strings_size_pre) ”
.

Definition longest_entail_wit_2_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((-1) <= best_idx) ”
.

Definition longest_entail_wit_2_split_goal_6 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((-1) <= best) ”
.

Definition longest_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (retval: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : ((-1) <= best)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (row_ptr = row_ptr_2) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_entail_wit_3_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (retval: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : ((-1) <= best)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition longest_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (retval: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : ((-1) <= best)) (PreH8 : ((-1) <= best_idx)) (PreH9 : (best_idx < strings_size_pre)) (PreH10 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_entail_wit_4_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len > best)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : ((-1) <= best)) (PreH6 : ((-1) <= best_idx)) (PreH7 : (best_idx < strings_size_pre)) (PreH8 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len > best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ”
  &&  emp
).

Definition longest_entail_wit_4_1_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len > best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i len ) ”
.

Definition longest_entail_wit_4_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (len <= best)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : ((-1) <= best)) (PreH6 : ((-1) <= best_idx)) (PreH7 : (best_idx < strings_size_pre)) (PreH8 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len <= best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
  &&  emp
).

Definition longest_entail_wit_4_2_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (len <= best)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : ((-1) <= best_idx)) (PreH8 : (best_idx < strings_size_pre)) (PreH9 : (len = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH10 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
.

Definition longest_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (longest_prefix_z_12 rows i best_idx best )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= best) ” 
  &&  “ (0 < strings_size_pre) ”
  &&  emp
).

Definition longest_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (best_idx < strings_size_pre) ”
.

Definition longest_entail_wit_5_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (0 <= best_idx) ”
.

Definition longest_entail_wit_5_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z)))))) ”
.

Definition longest_entail_wit_5_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (0 <= best) ”
.

Definition longest_entail_wit_5_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (longest_prefix_z_12 rows i best_idx best )) ,
  TT && emp 
|--
  “ (0 < strings_size_pre) ”
.

Definition longest_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best: Z) (best_idx_2: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth best_idx_2 rows __default__List_Z))))) (PreH2 : (0 < strings_size_pre)) (PreH3 : (0 <= best)) (PreH4 : (best = (row_len_z_12 ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH5 : (0 <= best_idx_2)) (PreH6 : (best_idx_2 < strings_size_pre)) (PreH7 : (rows_well_formed_12 rows strings_size_pre )) ,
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : ((-1) <= best)) (PreH5 : ((-1) <= best_idx)) (PreH6 : (best_idx < strings_size_pre)) (PreH7 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH9 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition longest_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (best_idx: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : ((-1) <= best)) (PreH5 : ((-1) <= best_idx)) (PreH6 : (best_idx < strings_size_pre)) (PreH7 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH9 : ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_partial_solve_wit_1 := longest_partial_solve_wit_1_pure -> longest_partial_solve_wit_1_aux.

Definition longest_partial_solve_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best: Z) (best_idx: Z)  __default__List_Z (PreH1 : (0 < strings_size_pre)) (PreH2 : (0 <= best)) (PreH3 : (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH4 : (0 <= best_idx)) (PreH5 : (best_idx < strings_size_pre)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth best_idx rows __default__List_Z)))) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best = (row_len_z_12 ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ”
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
Axiom proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Axiom proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Axiom proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Axiom proof_of_longest_entail_wit_4_1 : longest_entail_wit_4_1.
Axiom proof_of_longest_entail_wit_4_2 : longest_entail_wit_4_2.
Axiom proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Axiom proof_of_longest_return_wit_1 : longest_return_wit_1.
Axiom proof_of_longest_return_wit_2 : longest_return_wit_2.
Axiom proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Axiom proof_of_longest_partial_solve_wit_1 : longest_partial_solve_wit_1.
Axiom proof_of_longest_partial_solve_wit_2 : longest_partial_solve_wit_2.

End VC_Correct.
