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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (retval > best)) (PreH4 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 < strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : ((-1) <= best)) (PreH16 : (best < INT_MAX)) (PreH17 : ((-1) <= best_idx)) (PreH18 : (best_idx < strings_size_pre)) (PreH19 : (strings_size_pre <> 0)) (PreH20 : (0 <= strings_size_pre)) (PreH21 : (strings_size_pre <= 100)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (retval <= best)) (PreH4 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 < strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : ((-1) <= best)) (PreH16 : (best < INT_MAX)) (PreH17 : ((-1) <= best_idx)) (PreH18 : (best_idx < strings_size_pre)) (PreH19 : (strings_size_pre <> 0)) (PreH20 : (0 <= strings_size_pre)) (PreH21 : (strings_size_pre <= 100)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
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
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < INT_MAX) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < strings_size_pre) ” 
  &&  “ (strings_size_pre <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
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

Definition longest_entail_wit_2_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (retval > best)) (PreH4 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 < strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : ((-1) <= best)) (PreH16 : (best < INT_MAX)) (PreH17 : ((-1) <= best_idx)) (PreH18 : (best_idx < strings_size_pre)) (PreH19 : (strings_size_pre <> 0)) (PreH20 : (0 <= strings_size_pre)) (PreH21 : (strings_size_pre <= 100)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) i retval ) ” 
  &&  “ ((-1) <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ ((-1) <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (strings_size_pre <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (retval > best)) (PreH4 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 < strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : ((-1) <= best)) (PreH16 : (best < INT_MAX)) (PreH17 : ((-1) <= best_idx)) (PreH18 : (best_idx < strings_size_pre)) (PreH19 : (strings_size_pre <> 0)) (PreH20 : (0 <= strings_size_pre)) (PreH21 : (strings_size_pre <= 100)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i retval ) ”
  &&  emp
).

Definition longest_entail_wit_2_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (retval > best)) (PreH4 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 < strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : ((-1) <= best)) (PreH16 : (best < INT_MAX)) (PreH17 : ((-1) <= best_idx)) (PreH18 : (best_idx < strings_size_pre)) (PreH19 : (strings_size_pre <> 0)) (PreH20 : (0 <= strings_size_pre)) (PreH21 : (strings_size_pre <= 100)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i retval ) ”
.

Definition longest_entail_wit_2_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (retval <= best)) (PreH4 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 < strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : ((-1) <= best)) (PreH16 : (best < INT_MAX)) (PreH17 : ((-1) <= best_idx)) (PreH18 : (best_idx < strings_size_pre)) (PreH19 : (strings_size_pre <> 0)) (PreH20 : (0 <= strings_size_pre)) (PreH21 : (strings_size_pre <= 100)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (strings_size_pre <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (retval <= best)) (PreH4 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 < strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : ((-1) <= best)) (PreH16 : (best < INT_MAX)) (PreH17 : ((-1) <= best_idx)) (PreH18 : (best_idx < strings_size_pre)) (PreH19 : (strings_size_pre <> 0)) (PreH20 : (0 <= strings_size_pre)) (PreH21 : (strings_size_pre <= 100)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
  &&  emp
).

Definition longest_entail_wit_2_2_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (retval: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (retval <= best)) (PreH4 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH6 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH8 : (i < strings_size_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (0 < strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (longest_prefix_z_12 rows i best_idx best )) (PreH15 : ((-1) <= best)) (PreH16 : (best < INT_MAX)) (PreH17 : ((-1) <= best_idx)) (PreH18 : (best_idx < strings_size_pre)) (PreH19 : (strings_size_pre <> 0)) (PreH20 : (0 <= strings_size_pre)) (PreH21 : (strings_size_pre <= 100)) (PreH22 : (rows_well_formed_12 rows strings_size_pre )) (PreH23 : (problem_12_pre_z rows )) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
.

Definition longest_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx_2: Z) (best: Z) (i: Z) (row_ptr: Z) (PreH1 : ((-1) <= best)) (PreH2 : (best < INT_MAX)) (PreH3 : (0 <= best_idx_2)) (PreH4 : (best_idx_2 < strings_size_pre)) (PreH5 : (longest_prefix_z_12 rows strings_size_pre best_idx_2 best )) (PreH6 : (i >= strings_size_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (0 < strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (longest_prefix_z_12 rows i best_idx_2 best )) (PreH13 : ((-1) <= best)) (PreH14 : (best < INT_MAX)) (PreH15 : ((-1) <= best_idx_2)) (PreH16 : (best_idx_2 < strings_size_pre)) (PreH17 : (strings_size_pre <> 0)) (PreH18 : (0 <= strings_size_pre)) (PreH19 : (strings_size_pre <= 100)) (PreH20 : (rows_well_formed_12 rows strings_size_pre )) (PreH21 : (problem_12_pre_z rows )) ,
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (cur_v: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (longest_prefix_z_12 rows i best_idx best )) (PreH8 : ((-1) <= best)) (PreH9 : (best < INT_MAX)) (PreH10 : ((-1) <= best_idx)) (PreH11 : (best_idx < strings_size_pre)) (PreH12 : (strings_size_pre <> 0)) (PreH13 : (0 <= strings_size_pre)) (PreH14 : (strings_size_pre <= 100)) (PreH15 : (rows_well_formed_12 rows strings_size_pre )) (PreH16 : (problem_12_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ”
.

Definition longest_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (longest_prefix_z_12 rows i best_idx best )) (PreH8 : ((-1) <= best)) (PreH9 : (best < INT_MAX)) (PreH10 : ((-1) <= best_idx)) (PreH11 : (best_idx < strings_size_pre)) (PreH12 : (strings_size_pre <> 0)) (PreH13 : (0 <= strings_size_pre)) (PreH14 : (strings_size_pre <= 100)) (PreH15 : (rows_well_formed_12 rows strings_size_pre )) (PreH16 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (strings_size_pre <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_partial_solve_wit_1 := longest_partial_solve_wit_1_pure -> longest_partial_solve_wit_1_aux.

Definition longest_partial_solve_wit_2_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (row_ptr: Z) (PreH1 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH2 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (0 < strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (rows_well_formed_12 rows strings_size_pre )) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : ((-1) <= best)) (PreH11 : (best < INT_MAX)) (PreH12 : ((-1) <= best_idx)) (PreH13 : (best_idx < strings_size_pre)) (PreH14 : (strings_size_pre <> 0)) (PreH15 : (0 <= strings_size_pre)) (PreH16 : (strings_size_pre <= 100)) (PreH17 : (rows_well_formed_12 rows strings_size_pre )) (PreH18 : (problem_12_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition longest_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr: Z) (PreH1 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH2 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (0 < strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (rows_well_formed_12 rows strings_size_pre )) (PreH9 : (longest_prefix_z_12 rows i best_idx best )) (PreH10 : ((-1) <= best)) (PreH11 : (best < INT_MAX)) (PreH12 : ((-1) <= best_idx)) (PreH13 : (best_idx < strings_size_pre)) (PreH14 : (strings_size_pre <> 0)) (PreH15 : (0 <= strings_size_pre)) (PreH16 : (strings_size_pre <= 100)) (PreH17 : (rows_well_formed_12 rows strings_size_pre )) (PreH18 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (strings_size_pre <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition longest_partial_solve_wit_2 := longest_partial_solve_wit_2_pure -> longest_partial_solve_wit_2_aux.

Definition longest_partial_solve_wit_3_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH5 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (0 < strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (longest_prefix_z_12 rows i best_idx best )) (PreH13 : ((-1) <= best)) (PreH14 : (best < INT_MAX)) (PreH15 : ((-1) <= best_idx)) (PreH16 : (best_idx < strings_size_pre)) (PreH17 : (strings_size_pre <> 0)) (PreH18 : (0 <= strings_size_pre)) (PreH19 : (strings_size_pre <= 100)) (PreH20 : (rows_well_formed_12 rows strings_size_pre )) (PreH21 : (problem_12_pre_z rows )) ,
  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ”
.

Definition longest_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH5 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (0 < strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (longest_prefix_z_12 rows i best_idx best )) (PreH13 : ((-1) <= best)) (PreH14 : (best < INT_MAX)) (PreH15 : ((-1) <= best_idx)) (PreH16 : (best_idx < strings_size_pre)) (PreH17 : (strings_size_pre <> 0)) (PreH18 : (0 <= strings_size_pre)) (PreH19 : (strings_size_pre <= 100)) (PreH20 : (rows_well_formed_12 rows strings_size_pre )) (PreH21 : (problem_12_pre_z rows )) ,
  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (retval <= best) ” 
  &&  “ (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (strings_size_pre <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
.

Definition longest_partial_solve_wit_3 := longest_partial_solve_wit_3_pure -> longest_partial_solve_wit_3_aux.

Definition longest_partial_solve_wit_4_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH5 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (0 < strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (longest_prefix_z_12 rows i best_idx best )) (PreH13 : ((-1) <= best)) (PreH14 : (best < INT_MAX)) (PreH15 : ((-1) <= best_idx)) (PreH16 : (best_idx < strings_size_pre)) (PreH17 : (strings_size_pre <> 0)) (PreH18 : (0 <= strings_size_pre)) (PreH19 : (strings_size_pre <= 100)) (PreH20 : (rows_well_formed_12 rows strings_size_pre )) (PreH21 : (problem_12_pre_z rows )) ,
  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ”
.

Definition longest_partial_solve_wit_4_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH4 : (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )) (PreH5 : ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (0 < strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_12 rows strings_size_pre )) (PreH12 : (longest_prefix_z_12 rows i best_idx best )) (PreH13 : ((-1) <= best)) (PreH14 : (best < INT_MAX)) (PreH15 : ((-1) <= best_idx)) (PreH16 : (best_idx < strings_size_pre)) (PreH17 : (strings_size_pre <> 0)) (PreH18 : (0 <= strings_size_pre)) (PreH19 : (strings_size_pre <= 100)) (PreH20 : (rows_well_formed_12 rows strings_size_pre )) (PreH21 : (problem_12_pre_z rows )) ,
  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (retval > best) ” 
  &&  “ (retval = (string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (strings_size_pre <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
.

Definition longest_partial_solve_wit_4 := longest_partial_solve_wit_4_pure -> longest_partial_solve_wit_4_aux.

Definition longest_partial_solve_wit_5_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (cur_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (longest_prefix_z_12 rows i best_idx best )) (PreH8 : ((-1) <= best)) (PreH9 : (best < INT_MAX)) (PreH10 : ((-1) <= best_idx)) (PreH11 : (best_idx < strings_size_pre)) (PreH12 : (strings_size_pre <> 0)) (PreH13 : (0 <= strings_size_pre)) (PreH14 : (strings_size_pre <= 100)) (PreH15 : (rows_well_formed_12 rows strings_size_pre )) (PreH16 : (problem_12_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
|--
  “ (0 < strings_size_pre) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (cur_v: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (best <= INT_MAX)) (PreH4 : (len_v <= INT_MAX)) (PreH5 : (strings_size_pre >= INT_MIN)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (best >= INT_MIN)) (PreH8 : (len_v >= INT_MIN)) (PreH9 : (i >= strings_size_pre)) (PreH10 : (0 <= i)) (PreH11 : (i <= strings_size_pre)) (PreH12 : (0 < strings_size_pre)) (PreH13 : (strings_size_pre <= 100)) (PreH14 : (rows_well_formed_12 rows strings_size_pre )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : ((-1) <= best)) (PreH17 : (best < INT_MAX)) (PreH18 : ((-1) <= best_idx)) (PreH19 : (best_idx < strings_size_pre)) (PreH20 : (strings_size_pre <> 0)) (PreH21 : (0 <= strings_size_pre)) (PreH22 : (strings_size_pre <= 100)) (PreH23 : (rows_well_formed_12 rows strings_size_pre )) (PreH24 : (problem_12_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
|--
  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ”
).

Definition longest_partial_solve_wit_5_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (len_v: Z) (cur_v: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (best_idx <= INT_MAX)) (PreH3 : (best <= INT_MAX)) (PreH4 : (len_v <= INT_MAX)) (PreH5 : (strings_size_pre >= INT_MIN)) (PreH6 : (best_idx >= INT_MIN)) (PreH7 : (best >= INT_MIN)) (PreH8 : (len_v >= INT_MIN)) (PreH9 : (i >= strings_size_pre)) (PreH10 : (0 <= i)) (PreH11 : (i <= strings_size_pre)) (PreH12 : (0 < strings_size_pre)) (PreH13 : (strings_size_pre <= 100)) (PreH14 : (rows_well_formed_12 rows strings_size_pre )) (PreH15 : (longest_prefix_z_12 rows i best_idx best )) (PreH16 : ((-1) <= best)) (PreH17 : (best < INT_MAX)) (PreH18 : ((-1) <= best_idx)) (PreH19 : (best_idx < strings_size_pre)) (PreH20 : (strings_size_pre <> 0)) (PreH21 : (0 <= strings_size_pre)) (PreH22 : (strings_size_pre <= 100)) (PreH23 : (rows_well_formed_12 rows strings_size_pre )) (PreH24 : (problem_12_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
|--
  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ”
.

Definition longest_partial_solve_wit_5_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 < strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) (PreH7 : (longest_prefix_z_12 rows i best_idx best )) (PreH8 : ((-1) <= best)) (PreH9 : (best < INT_MAX)) (PreH10 : ((-1) <= best_idx)) (PreH11 : (best_idx < strings_size_pre)) (PreH12 : (strings_size_pre <> 0)) (PreH13 : (0 <= strings_size_pre)) (PreH14 : (strings_size_pre <= 100)) (PreH15 : (rows_well_formed_12 rows strings_size_pre )) (PreH16 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 < strings_size_pre) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ” 
  &&  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 < strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ ((-1) <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (strings_size_pre <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_partial_solve_wit_5 := longest_partial_solve_wit_5_pure -> longest_partial_solve_wit_5_aux.

Definition longest_which_implies_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ”
  &&  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition longest_which_implies_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition longest_which_implies_wit_1_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition longest_which_implies_wit_1_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition longest_which_implies_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_which_implies_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_which_implies_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best: Z) (best_idx: Z) (PreH1 : (0 < strings_size_pre)) (PreH2 : ((-1) <= best)) (PreH3 : (best < INT_MAX)) (PreH4 : (longest_prefix_z_12 rows strings_size_pre best_idx best )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best: Z) (best_idx: Z) (PreH1 : (0 < strings_size_pre)) (PreH2 : ((-1) <= best)) (PreH3 : (best < INT_MAX)) (PreH4 : (longest_prefix_z_12 rows strings_size_pre best_idx best )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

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
Axiom proof_of_longest_return_wit_1 : longest_return_wit_1.
Axiom proof_of_longest_return_wit_2 : longest_return_wit_2.
Axiom proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Axiom proof_of_longest_partial_solve_wit_1 : longest_partial_solve_wit_1.
Axiom proof_of_longest_partial_solve_wit_2_pure : longest_partial_solve_wit_2_pure.
Axiom proof_of_longest_partial_solve_wit_2 : longest_partial_solve_wit_2.
Axiom proof_of_longest_partial_solve_wit_3_pure : longest_partial_solve_wit_3_pure.
Axiom proof_of_longest_partial_solve_wit_3 : longest_partial_solve_wit_3.
Axiom proof_of_longest_partial_solve_wit_4_pure : longest_partial_solve_wit_4_pure.
Axiom proof_of_longest_partial_solve_wit_4 : longest_partial_solve_wit_4.
Axiom proof_of_longest_partial_solve_wit_5_pure : longest_partial_solve_wit_5_pure.
Axiom proof_of_longest_partial_solve_wit_5 : longest_partial_solve_wit_5.
Axiom proof_of_longest_which_implies_wit_1 : longest_which_implies_wit_1.
Axiom proof_of_longest_which_implies_wit_2 : longest_which_implies_wit_2.
Axiom proof_of_longest_which_implies_wit_3 : longest_which_implies_wit_3.

End VC_Correct.
