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
Require Import SimpleC.EE.CAV.verify_20260626_16504110279_p028_concatenate.string_lib.
Require Import SimpleC.EE.CAV.verify_20260626_16504110279_p028_concatenate.deps.p028_concatenate.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Require Import SimpleC.EE.CAV.verify_20260626_16504110279_p028_concatenate.string_strategy_goal.
Require Import SimpleC.EE.CAV.verify_20260626_16504110279_p028_concatenate.string_strategy_proof.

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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_v: Z) (k_v: Z) (len_v: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + retval )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_v: Z) (k_v: Z) (len_v: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + retval )) ”
).

Definition concatenate_safety_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_v: Z) (k_v: Z) (len_v: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((total + retval ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_v: Z) (k_v: Z) (len_v: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (total + retval )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_v: Z) (k_v: Z) (len_v: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> (total + retval ))
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (cur_v: Z) (len_v: Z) (len0_v: Z) (k_v: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.undef_full retval total )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (len0_v: Z) (cur_v: Z) (i: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total)) (PreH7 : (row_ptr = cur_v)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (total_prefix_state_28 rows strings_size_pre total )) (PreH17 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (0 <= k)) (PreH7 : ((k + j ) < total)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((k + len ) < total)) (PreH11 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (total_prefix_state_28 rows strings_size_pre total )) (PreH18 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j ) (app (out_l) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + j ) total )
|--
  “ ((k + j ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + j )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (0 <= (k + j ))) (PreH2 : (j < len)) (PreH3 : (0 <= j)) (PreH4 : (j <= len)) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : ((k + j ) < total)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((k + len ) < total)) (PreH12 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (total_prefix_state_28 rows strings_size_pre total )) (PreH19 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharArray.full out ((k + j ) + 1 ) (app ((app (out_l) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))))) ((cons ((Znth j (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + j ) + 1 ) total )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition concatenate_safety_wit_14 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (0 <= k)) (PreH7 : ((k + j ) < total)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((k + len ) < total)) (PreH11 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (total_prefix_state_28 rows strings_size_pre total )) (PreH18 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j ) (app (out_l) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + j ) total )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_15 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (0 <= k)) (PreH7 : ((k + j ) < total)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((k + len ) < total)) (PreH11 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (total_prefix_state_28 rows strings_size_pre total )) (PreH18 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> (k + len ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (k + j ) (app (out_l) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + j ) total )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_16 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (cur_v: Z) (len_v: Z) (len0_v: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (cur_v: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (row_ptr = cur_v) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
).

Definition concatenate_entail_wit_2_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ”
.

Definition concatenate_entail_wit_2_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_2_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_2_split_goal_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_2_split_goal_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_2_split_goal_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
.

Definition concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) (total + retval ) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + retval ) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_3_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + retval ) ) ”
.

Definition concatenate_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cur_v: Z) (i: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k_v: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows 0 k_v out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full retval k_v out_l )
  **  (CharArray.undef_seg retval k_v total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k_v: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows i total )) ,
  (CharArray.undef_full retval total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows 0 k_v out_l ) ”
  &&  (CharArray.full retval k_v out_l )
  **  (CharArray.undef_seg retval k_v total )
).

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z))  (cur_v: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total) ” 
  &&  “ (row_ptr = cur_v) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
).

Definition concatenate_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ”
.

Definition concatenate_entail_wit_5_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_5_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_5_split_goal_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_5_split_goal_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_5_split_goal_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total) ”
.

Definition concatenate_entail_wit_5_split_goal_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
.

Definition concatenate_entail_wit_6 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (len0_v: Z) (cur_v: Z) (i: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total)) (PreH7 : (row_ptr = cur_v)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (total_prefix_state_28 rows strings_size_pre total )) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 0 ) < total) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out (k + 0 ) (app (out_l) ((sublist (0) (0) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + 0 ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (len0_v: Z) (cur_v: Z) (i: Z) (k: Z) (total: Z) (out: Z) (retval: Z) (PreH1 : (len0_v <= INT_MAX)) (PreH2 : (len0_v >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total)) (PreH9 : (row_ptr = cur_v)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH18 : (total_prefix_state_28 rows strings_size_pre total )) (PreH19 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharArray.full out k out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + 0 ) < total) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out (k + 0 ) (app (out_l) ((sublist (0) (0) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
).

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l_2: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (0 <= (k + j ))) (PreH2 : (j < len)) (PreH3 : (0 <= j)) (PreH4 : (j <= len)) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : ((k + j ) < total)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((k + len ) < total)) (PreH12 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (total_prefix_state_28 rows strings_size_pre total )) (PreH19 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full out ((k + j ) + 1 ) (app ((app (out_l_2) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))))) ((cons ((Znth j (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg out ((k + j ) + 1 ) total )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + (j + 1 ) ) < total) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out (k + (j + 1 ) ) (app (out_l) ((sublist (0) ((j + 1 )) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + (j + 1 ) ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (0 <= ((k + j ) + 1 ))) (PreH2 : (0 <= (k + j ))) (PreH3 : (j < len)) (PreH4 : (0 <= j)) (PreH5 : (j <= len)) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (0 <= k)) (PreH9 : ((k + j ) < total)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((k + len ) < total)) (PreH13 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH15 : (rows_well_formed_28 rows strings_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH17 : (problem_28_pre_z rows )) (PreH18 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (total_prefix_state_28 rows strings_size_pre total )) (PreH20 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full out ((k + j ) + 1 ) (app ((app (out_l_2) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))))) ((cons ((Znth j (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) 0)) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + (j + 1 ) ) < total) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharArray.full out (k + (j + 1 ) ) (app (out_l) ((sublist (0) ((j + 1 )) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
).

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l_2: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j >= len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (0 <= k)) (PreH7 : ((k + j ) < total)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((k + len ) < total)) (PreH11 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (total_prefix_state_28 rows strings_size_pre total )) (PreH18 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out (k + j ) (app (out_l_2) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + j ) total )
|--
  EX (out_l: (@list Z))  (len0_v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ”
  &&  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l_2: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (0 <= (k + j ))) (PreH2 : (j >= len)) (PreH3 : (0 <= j)) (PreH4 : (j <= len)) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : ((k + j ) < total)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((k + len ) < total)) (PreH12 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (total_prefix_state_28 rows strings_size_pre total )) (PreH19 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out (k + j ) (app (out_l_2) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
|--
  EX (out_l: (@list Z))  (len0_v: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ”
  &&  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
).

Definition concatenate_return_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) ,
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
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l_2: (@list Z)) (total: Z) (k: Z) (i: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full out (k + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_partial_solve_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
.

Definition concatenate_partial_solve_wit_2_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_v: Z) (k_v: Z) (len0_v: Z) (len_v: Z) (cur_v: Z) (i: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (row_ptr = cur_v)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (total_prefix_state_28 rows i total )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cur_v: Z) (i: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (row_ptr = cur_v)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (row_ptr = cur_v) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (cur_v: Z) (len_v: Z) (len0_v: Z) (k_v: Z) (out_v: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total_prefix_state_28 rows i total )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (cur_v: Z) (len_v: Z) (len0_v: Z) (k_v: Z) (out_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len_v <= INT_MAX)) (PreH3 : (len0_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (len_v >= INT_MIN)) (PreH8 : (len0_v >= INT_MIN)) (PreH9 : (k_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (total_prefix_state_28 rows i total )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_3_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (cur_v: Z) (len_v: Z) (len0_v: Z) (k_v: Z) (out_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len_v <= INT_MAX)) (PreH3 : (len0_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (len_v >= INT_MIN)) (PreH8 : (len0_v >= INT_MIN)) (PreH9 : (k_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (total_prefix_state_28 rows i total )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ”
.

Definition concatenate_partial_solve_wit_3_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (cur_v: Z) (len_v: Z) (len0_v: Z) (k_v: Z) (out_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len_v <= INT_MAX)) (PreH3 : (len0_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (len_v >= INT_MIN)) (PreH8 : (len0_v >= INT_MIN)) (PreH9 : (k_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (total_prefix_state_28 rows i total )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ” 
  &&  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (total: Z) (k: Z) (i: Z)  __default__List_Z (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_5_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (len0_v: Z) (len_v: Z) (cur_v: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_5_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (cur_v: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) ) < total) ” 
  &&  “ (row_ptr = cur_v) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_5 := concatenate_partial_solve_wit_5_pure -> concatenate_partial_solve_wit_5_aux.

Definition concatenate_partial_solve_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (j < len)) (PreH2 : (0 <= j)) (PreH3 : (j <= len)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (0 <= k)) (PreH7 : ((k + j ) < total)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((k + len ) < total)) (PreH11 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (total_prefix_state_28 rows strings_size_pre total )) (PreH18 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out (k + j ) (app (out_l) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + j ) total )
|--
  “ (0 <= (k + j )) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + j ) < total) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (((row_ptr + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) 0))
  **  (CharArray.missing_i row_ptr j 0 len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out (k + j ) (app (out_l) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + j ) total )
.

Definition concatenate_partial_solve_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (row_ptr: Z) (total: Z) (k: Z) (i: Z) (len: Z) (j: Z) (PreH1 : (0 <= (k + j ))) (PreH2 : (j < len)) (PreH3 : (0 <= j)) (PreH4 : (j <= len)) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : ((k + j ) < total)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((k + len ) < total)) (PreH12 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : (total_prefix_state_28 rows strings_size_pre total )) (PreH19 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out (k + j ) (app (out_l) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
  **  (CharArray.undef_seg out (k + j ) total )
|--
  “ (0 <= (k + j )) ” 
  &&  “ (j < len) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + j ) < total) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (((out + ((k + j ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (k + j ) (k + j ) total )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out (k + j ) (app (out_l) ((sublist (0) (j) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) )
.

Definition concatenate_partial_solve_wit_8 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_l: (@list Z)) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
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
Axiom proof_of_concatenate_safety_wit_14 : concatenate_safety_wit_14.
Axiom proof_of_concatenate_safety_wit_15 : concatenate_safety_wit_15.
Axiom proof_of_concatenate_safety_wit_16 : concatenate_safety_wit_16.
Axiom proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Axiom proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Axiom proof_of_concatenate_entail_wit_3 : concatenate_entail_wit_3.
Axiom proof_of_concatenate_entail_wit_4 : concatenate_entail_wit_4.
Axiom proof_of_concatenate_entail_wit_5 : concatenate_entail_wit_5.
Axiom proof_of_concatenate_entail_wit_6 : concatenate_entail_wit_6.
Axiom proof_of_concatenate_entail_wit_7 : concatenate_entail_wit_7.
Axiom proof_of_concatenate_entail_wit_8 : concatenate_entail_wit_8.
Axiom proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Axiom proof_of_concatenate_partial_solve_wit_1 : concatenate_partial_solve_wit_1.
Axiom proof_of_concatenate_partial_solve_wit_2_pure : concatenate_partial_solve_wit_2_pure.
Axiom proof_of_concatenate_partial_solve_wit_2 : concatenate_partial_solve_wit_2.
Axiom proof_of_concatenate_partial_solve_wit_3_pure : concatenate_partial_solve_wit_3_pure.
Axiom proof_of_concatenate_partial_solve_wit_3 : concatenate_partial_solve_wit_3.
Axiom proof_of_concatenate_partial_solve_wit_4 : concatenate_partial_solve_wit_4.
Axiom proof_of_concatenate_partial_solve_wit_5_pure : concatenate_partial_solve_wit_5_pure.
Axiom proof_of_concatenate_partial_solve_wit_5 : concatenate_partial_solve_wit_5.
Axiom proof_of_concatenate_partial_solve_wit_6 : concatenate_partial_solve_wit_6.
Axiom proof_of_concatenate_partial_solve_wit_7 : concatenate_partial_solve_wit_7.
Axiom proof_of_concatenate_partial_solve_wit_8 : concatenate_partial_solve_wit_8.

End VC_Correct.
