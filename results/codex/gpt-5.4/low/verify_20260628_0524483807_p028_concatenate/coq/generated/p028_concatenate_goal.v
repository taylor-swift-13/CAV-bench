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
Require Import p028_concatenate.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function concatenate -----*)

Definition concatenate_safety_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition concatenate_safety_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "total" ) )) # Int  |-> 1)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 1)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "len0" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 1)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "len0" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 1)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "len0" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 1)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "len0" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 1)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (out: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + retval )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (out: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + retval )) ”
).

Definition concatenate_safety_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (out: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (out: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (total + retval )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows (i + 1 ) total )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (len: Z) (len0: Z) (cur: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.undef_full retval total )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (i: Z) (len0: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((k + len ) <= total)) (PreH8 : (out <> 0)) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH15 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg (out + ((k + len ) * sizeof(CHAR) ) ) 0 (total - (k + len ) ) )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (i: Z) (len0: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((k + len ) <= total)) (PreH8 : (out <> 0)) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH15 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (k + len ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg (out + ((k + len ) * sizeof(CHAR) ) ) 0 (total - (k + len ) ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out: Z) (cur: Z) (len0: Z) (len: Z) (total: Z) (k: Z) (PreH1 : (out <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH8 : (copy_prefix_state_28 rows strings_size_pre k out_l )) (PreH9 : ((k + 1 ) = total)) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_entail_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows 0 1 ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (total_prefix_state_28 rows 0 1 ) ”
  &&  emp
).

Definition concatenate_entail_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (total_prefix_state_28 rows 0 1 ) ”
.

Definition concatenate_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_2_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_2_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_2_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_2_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) (total + retval ) ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + retval ) ) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + retval ) ) ”
.

Definition concatenate_entail_wit_4_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_4_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows (i + 1 ) total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) total ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= strings_size_pre)) (PreH4 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows (i + 1 ) total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= (i + 1 ))) (PreH3 : ((i + 1 ) <= strings_size_pre)) (PreH4 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows (i + 1 ) total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_6 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows 0 k out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full retval k out_l )
  **  (CharArray.undef_seg retval k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharArray.undef_full retval total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows 0 k out_l ) ”
  &&  (CharArray.full retval k out_l )
  **  (CharArray.undef_seg retval k total )
).

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_ptr: Z)  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_7_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_7_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_7_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_7_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_7_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH14 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_8_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (retval = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ ((k + retval ) <= total) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg (out + (k * sizeof(CHAR) ) ) retval (total - k ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) <= total) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg (out + (k * sizeof(CHAR) ) ) retval (total - k ) )
).

Definition concatenate_entail_wit_9_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) <= total) ”
.

Definition concatenate_entail_wit_9_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_9_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (retval = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_9_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_9_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg (out + (k * sizeof(CHAR) ) ) retval (total - k ) )
.

Definition concatenate_entail_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((k + len ) <= total)) (PreH10 : (out <> 0)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH21 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg (out + (k * sizeof(CHAR) ) ) len (total - k ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) <= total) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg (out + ((k + len ) * sizeof(CHAR) ) ) 0 (total - (k + len ) ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((k + len ) <= total)) (PreH10 : (out <> 0)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH21 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg (out + (k * sizeof(CHAR) ) ) len (total - k ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) <= total) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) ) ”
  &&  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) (total - (k + len ) ) )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((k + len ) <= total)) (PreH8 : (out <> 0)) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH15 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_2) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l_2) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg (out + ((k + len ) * sizeof(CHAR) ) ) 0 (total - (k + len ) ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((k + len ) <= total)) (PreH9 : (out <> 0)) (PreH10 : (0 <= strings_size_pre)) (PreH11 : (strings_size_pre <= 100)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH16 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_2) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_seg (out + ((k + len ) * sizeof(CHAR) ) ) 0 (total - (k + len ) ) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_seg out (k + len ) total )
).

Definition concatenate_entail_wit_11_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((k + len ) <= total)) (PreH9 : (out <> 0)) (PreH10 : (0 <= strings_size_pre)) (PreH11 : (strings_size_pre <= 100)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH16 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_2) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_seg (out + ((k + len ) * sizeof(CHAR) ) ) 0 (total - (k + len ) ) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_seg out (k + len ) total )
.

Definition concatenate_entail_wit_12 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ ((k + 1 ) = total) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ ((k + 1 ) = total) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l_2 ) ”
  &&  emp
).

Definition concatenate_entail_wit_12_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ ((k + 1 ) = total) ”
.

Definition concatenate_entail_wit_12_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ (copy_prefix_state_28 rows strings_size_pre k out_l_2 ) ”
.

Definition concatenate_return_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= k)) (PreH2 : (out <> 0)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH10 : ((k + 1 ) = total)) ,
  (CharArray.full out (k + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (out <> 0)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH10 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH11 : ((k + 1 ) = total)) ,
  (CharArray.full out (k + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_partial_solve_wit_1_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (total_prefix_state_28 rows i total )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_1 := concatenate_partial_solve_wit_1_pure -> concatenate_partial_solve_wit_1_aux.

Definition concatenate_partial_solve_wit_2_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (cur: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (cur: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (strings_size_pre <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (len <= INT_MAX)) (PreH5 : (len0 <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (strings_size_pre >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len >= INT_MIN)) (PreH10 : (len0 >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (0 <= strings_size_pre)) (PreH15 : (strings_size_pre <= 100)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) (PreH19 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_2_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (cur: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (strings_size_pre <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (len <= INT_MAX)) (PreH5 : (len0 <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (strings_size_pre >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len >= INT_MIN)) (PreH10 : (len0 >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (0 <= strings_size_pre)) (PreH15 : (strings_size_pre <= 100)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) (PreH19 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ”
.

Definition concatenate_partial_solve_wit_2_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (cur: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (strings_size_pre <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (len <= INT_MAX)) (PreH5 : (len0 <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (strings_size_pre >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len >= INT_MIN)) (PreH10 : (len0 >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (0 <= strings_size_pre)) (PreH15 : (strings_size_pre <= 100)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) (PreH19 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ” 
  &&  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (i: Z) (len0: Z) (len: Z) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH14 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH14 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (i: Z) (len0: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((k + len ) <= total)) (PreH8 : (out <> 0)) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : (problem_28_pre_z rows )) (PreH18 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH19 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg (out + (k * sizeof(CHAR) ) ) len (total - k ) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_4_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((k + len ) <= total)) (PreH8 : (out <> 0)) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : (problem_28_pre_z rows )) (PreH18 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH19 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg (out + (k * sizeof(CHAR) ) ) len (total - k ) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) <= total) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg (out + (k * sizeof(CHAR) ) ) len (total - k ) )
.

Definition concatenate_partial_solve_wit_4 := concatenate_partial_solve_wit_4_pure -> concatenate_partial_solve_wit_4_aux.

Definition concatenate_partial_solve_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out: Z) (total: Z) (k: Z) (PreH1 : (out <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH8 : (copy_prefix_state_28 rows strings_size_pre k out_l )) (PreH9 : ((k + 1 ) = total)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= k) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ ((k + 1 ) = total) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_concatenate_safety_wit_1 : concatenate_safety_wit_1.
Axiom proof_of_concatenate_safety_wit_2 : concatenate_safety_wit_2.
Axiom proof_of_concatenate_safety_wit_3 : concatenate_safety_wit_3.
Axiom proof_of_concatenate_safety_wit_4 : concatenate_safety_wit_4.
Axiom proof_of_concatenate_safety_wit_5 : concatenate_safety_wit_5.
Axiom proof_of_concatenate_safety_wit_6 : concatenate_safety_wit_6.
Axiom proof_of_concatenate_safety_wit_7 : concatenate_safety_wit_7.
Axiom proof_of_concatenate_safety_wit_8 : concatenate_safety_wit_8.
Axiom proof_of_concatenate_safety_wit_9 : concatenate_safety_wit_9.
Axiom proof_of_concatenate_safety_wit_10 : concatenate_safety_wit_10.
Axiom proof_of_concatenate_safety_wit_11 : concatenate_safety_wit_11.
Axiom proof_of_concatenate_safety_wit_12 : concatenate_safety_wit_12.
Axiom proof_of_concatenate_safety_wit_13 : concatenate_safety_wit_13.
Axiom proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Axiom proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Axiom proof_of_concatenate_entail_wit_3 : concatenate_entail_wit_3.
Axiom proof_of_concatenate_entail_wit_4 : concatenate_entail_wit_4.
Axiom proof_of_concatenate_entail_wit_5 : concatenate_entail_wit_5.
Axiom proof_of_concatenate_entail_wit_6 : concatenate_entail_wit_6.
Axiom proof_of_concatenate_entail_wit_7 : concatenate_entail_wit_7.
Axiom proof_of_concatenate_entail_wit_8 : concatenate_entail_wit_8.
Axiom proof_of_concatenate_entail_wit_9 : concatenate_entail_wit_9.
Axiom proof_of_concatenate_entail_wit_10 : concatenate_entail_wit_10.
Axiom proof_of_concatenate_entail_wit_11 : concatenate_entail_wit_11.
Axiom proof_of_concatenate_entail_wit_12 : concatenate_entail_wit_12.
Axiom proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Axiom proof_of_concatenate_partial_solve_wit_1_pure : concatenate_partial_solve_wit_1_pure.
Axiom proof_of_concatenate_partial_solve_wit_1 : concatenate_partial_solve_wit_1.
Axiom proof_of_concatenate_partial_solve_wit_2_pure : concatenate_partial_solve_wit_2_pure.
Axiom proof_of_concatenate_partial_solve_wit_2 : concatenate_partial_solve_wit_2.
Axiom proof_of_concatenate_partial_solve_wit_3_pure : concatenate_partial_solve_wit_3_pure.
Axiom proof_of_concatenate_partial_solve_wit_3 : concatenate_partial_solve_wit_3.
Axiom proof_of_concatenate_partial_solve_wit_4_pure : concatenate_partial_solve_wit_4_pure.
Axiom proof_of_concatenate_partial_solve_wit_4 : concatenate_partial_solve_wit_4.
Axiom proof_of_concatenate_partial_solve_wit_5 : concatenate_partial_solve_wit_5.

End VC_Correct.
