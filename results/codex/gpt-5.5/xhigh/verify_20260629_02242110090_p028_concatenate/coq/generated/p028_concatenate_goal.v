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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH11 : (0 < (total + len0 ))) (PreH12 : ((total + len0 ) < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH18 : (valid_string row_payload )) (PreH19 : (all_ascii row_payload )) (PreH20 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH21 : ((string_length (row_payload)) < INT_MAX)) (PreH22 : ((Zlength (row_payload)) = len0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows (i + 1 ) total )) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full out total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 <= (k + len ))) (PreH17 : ((k + len ) < total)) (PreH18 : ((k + len ) < INT_MAX)) (PreH19 : (0 < total)) (PreH20 : (total < INT_MAX)) (PreH21 : (rows_well_formed_28 rows strings_size_pre )) (PreH22 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH23 : (problem_28_pre_z rows )) (PreH24 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH25 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH26 : (valid_string row_payload )) (PreH27 : (all_ascii row_payload )) (PreH28 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH29 : ((string_length (row_payload)) < INT_MAX)) (PreH30 : ((Zlength (row_payload)) = len)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len row_payload )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur_v: Z) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (copy_prefix_state_28 rows (i + 1 ) k out_l )) (PreH10 : (out_l = (concat_prefix_payload_28 (rows) ((i + 1 ))))) (PreH11 : (k = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur_v: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (out <> 0)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (copy_prefix_state_28 rows strings_size_pre k out_l )) (PreH8 : (out_l = (concat_prefix_payload_28 (rows) (strings_size_pre)))) (PreH9 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH10 : (total = (k + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < total)) (PreH13 : (0 < total)) (PreH14 : (total < INT_MAX)) (PreH15 : (rows_well_formed_28 rows strings_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH17 : (problem_28_pre_z rows )) (PreH18 : (problem_28_spec_z rows out_l )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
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
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows 0 1 ) ” 
  &&  “ (0 < 1) ” 
  &&  “ (1 < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z)  (row_payload: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = (string_length (row_payload))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_2_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_2_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_2_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_2_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_2_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_2_split_goal_6 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows i total )) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH16 : (valid_string row_payload_2 )) (PreH17 : (all_ascii row_payload_2 )) (PreH18 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH19 : ((string_length (row_payload_2)) < INT_MAX)) (PreH20 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_payload: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = (string_length (row_payload))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH17 : (valid_string row_payload_2 )) (PreH18 : (all_ascii row_payload_2 )) (PreH19 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH20 : ((string_length (row_payload_2)) < INT_MAX)) (PreH21 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH16 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH17 : (valid_string row_payload_2 )) (PreH18 : (all_ascii row_payload_2 )) (PreH19 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH20 : ((string_length (row_payload_2)) < INT_MAX)) (PreH21 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH18 : (valid_string row_payload_2 )) (PreH19 : (all_ascii row_payload_2 )) (PreH20 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH21 : ((string_length (row_payload_2)) < INT_MAX)) (PreH22 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (row_payload: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (0 < (total + retval )) ” 
  &&  “ ((total + retval ) < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = retval) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH18 : (valid_string row_payload_2 )) (PreH19 : (all_ascii row_payload_2 )) (PreH20 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH21 : ((string_length (row_payload_2)) < INT_MAX)) (PreH22 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  TT && emp 
|--
  “ ((total + retval ) < INT_MAX) ” 
  &&  “ (0 < (total + retval )) ” 
  &&  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH18 : (valid_string row_payload_2 )) (PreH19 : (all_ascii row_payload_2 )) (PreH20 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH21 : ((string_length (row_payload_2)) < INT_MAX)) (PreH22 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  TT && emp 
|--
  “ ((total + retval ) < INT_MAX) ”
.

Definition concatenate_entail_wit_4_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH18 : (valid_string row_payload_2 )) (PreH19 : (all_ascii row_payload_2 )) (PreH20 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH21 : ((string_length (row_payload_2)) < INT_MAX)) (PreH22 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  TT && emp 
|--
  “ (0 < (total + retval )) ”
.

Definition concatenate_entail_wit_4_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH18 : (valid_string row_payload_2 )) (PreH19 : (all_ascii row_payload_2 )) (PreH20 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH21 : ((string_length (row_payload_2)) < INT_MAX)) (PreH22 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  TT && emp 
|--
  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ”
.

Definition concatenate_entail_wit_4_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_payload_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH18 : (valid_string row_payload_2 )) (PreH19 : (all_ascii row_payload_2 )) (PreH20 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH21 : ((string_length (row_payload_2)) < INT_MAX)) (PreH22 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH11 : (0 < (total + len0 ))) (PreH12 : ((total + len0 ) < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH18 : (valid_string row_payload )) (PreH19 : (all_ascii row_payload )) (PreH20 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH21 : ((string_length (row_payload)) < INT_MAX)) (PreH22 : ((Zlength (row_payload)) = len0)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ” 
  &&  “ (0 < (total + len0 )) ” 
  &&  “ ((total + len0 ) < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH12 : (0 < (total + len0 ))) (PreH13 : ((total + len0 ) < INT_MAX)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH19 : (valid_string row_payload )) (PreH20 : (all_ascii row_payload )) (PreH21 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH22 : ((string_length (row_payload)) < INT_MAX)) (PreH23 : ((Zlength (row_payload)) = len0)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH12 : (0 < (total + len0 ))) (PreH13 : ((total + len0 ) < INT_MAX)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH19 : (valid_string row_payload )) (PreH20 : (all_ascii row_payload )) (PreH21 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH22 : ((string_length (row_payload)) < INT_MAX)) (PreH23 : ((Zlength (row_payload)) = len0)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
.

Definition concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH12 : (0 < (total + len0 ))) (PreH13 : ((total + len0 ) < INT_MAX)) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH18 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH19 : (valid_string row_payload )) (PreH20 : (all_ascii row_payload )) (PreH21 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH22 : ((string_length (row_payload)) < INT_MAX)) (PreH23 : ((Zlength (row_payload)) = len0)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows (i + 1 ) total )) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (total_prefix_state_28 rows strings_size_pre total ) ”
  &&  emp
).

Definition concatenate_entail_wit_7_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len0: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (total_prefix_state_28 rows strings_size_pre total ) ”
.

Definition concatenate_entail_wit_8 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (out = 0)) (PreH3 : (k = 0)) (PreH4 : (len = 0)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (total_prefix_state_28 rows strings_size_pre total )) (PreH8 : (0 < total)) (PreH9 : (total < INT_MAX)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (retval <> 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full retval total )
.

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full out total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows 0 k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (0))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (0))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full out total )
|--
  “ (k = (concat_prefix_len_28 (rows) (0))) ” 
  &&  “ ((@nil Z) = (concat_prefix_payload_28 (rows) (0))) ” 
  &&  “ (copy_prefix_state_28 rows 0 k (@nil Z) ) ” 
  &&  “ (0 <= strings_size_pre) ”
  &&  (CharArray.undef_full out total )
).

Definition concatenate_entail_wit_9_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full out total )
|--
  “ (k = (concat_prefix_len_28 (rows) (0))) ”
.

Definition concatenate_entail_wit_9_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full out total )
|--
  “ ((@nil Z) = (concat_prefix_payload_28 (rows) (0))) ”
.

Definition concatenate_entail_wit_9_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full out total )
|--
  “ (copy_prefix_state_28 rows 0 k (@nil Z) ) ”
.

Definition concatenate_entail_wit_9_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full out total )
|--
  “ (0 <= strings_size_pre) ”
.

Definition concatenate_entail_wit_9_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full out total )
|--
  (CharArray.undef_full out total )
.

Definition concatenate_entail_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_ptr: Z)  (row_payload: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = (string_length (row_payload))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_10_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_10_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_10_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_10_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_10_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_10_split_goal_6 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_10_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH10 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) (PreH19 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH21 : (valid_string row_payload_2 )) (PreH22 : (all_ascii row_payload_2 )) (PreH23 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH24 : ((string_length (row_payload_2)) < INT_MAX)) (PreH25 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_payload: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = (string_length (row_payload))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH21 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH22 : (valid_string row_payload_2 )) (PreH23 : (all_ascii row_payload_2 )) (PreH24 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH25 : ((string_length (row_payload_2)) < INT_MAX)) (PreH26 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_11_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH21 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH22 : (valid_string row_payload_2 )) (PreH23 : (all_ascii row_payload_2 )) (PreH24 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH25 : ((string_length (row_payload_2)) < INT_MAX)) (PreH26 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_12 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH23 : (valid_string row_payload_2 )) (PreH24 : (all_ascii row_payload_2 )) (PreH25 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH26 : ((string_length (row_payload_2)) < INT_MAX)) (PreH27 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_payload: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ ((k + retval ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= (k + retval )) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ ((k + retval ) < INT_MAX) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = retval) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval row_payload )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH23 : (valid_string row_payload_2 )) (PreH24 : (all_ascii row_payload_2 )) (PreH25 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH26 : ((string_length (row_payload_2)) < INT_MAX)) (PreH27 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) < INT_MAX) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ (0 <= (k + retval )) ” 
  &&  “ ((k + retval ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= retval) ”
  &&  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
).

Definition concatenate_entail_wit_12_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH23 : (valid_string row_payload_2 )) (PreH24 : (all_ascii row_payload_2 )) (PreH25 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH26 : ((string_length (row_payload_2)) < INT_MAX)) (PreH27 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) < INT_MAX) ”
.

Definition concatenate_entail_wit_12_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH23 : (valid_string row_payload_2 )) (PreH24 : (all_ascii row_payload_2 )) (PreH25 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH26 : ((string_length (row_payload_2)) < INT_MAX)) (PreH27 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) < total) ”
.

Definition concatenate_entail_wit_12_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH23 : (valid_string row_payload_2 )) (PreH24 : (all_ascii row_payload_2 )) (PreH25 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH26 : ((string_length (row_payload_2)) < INT_MAX)) (PreH27 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= (k + retval )) ”
.

Definition concatenate_entail_wit_12_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH23 : (valid_string row_payload_2 )) (PreH24 : (all_ascii row_payload_2 )) (PreH25 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH26 : ((string_length (row_payload_2)) < INT_MAX)) (PreH27 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ”
.

Definition concatenate_entail_wit_12_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH23 : (valid_string row_payload_2 )) (PreH24 : (all_ascii row_payload_2 )) (PreH25 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH26 : ((string_length (row_payload_2)) < INT_MAX)) (PreH27 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_12_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 < total)) (PreH17 : (total < INT_MAX)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH22 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH23 : (valid_string row_payload_2 )) (PreH24 : (all_ascii row_payload_2 )) (PreH25 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH26 : ((string_length (row_payload_2)) < INT_MAX)) (PreH27 : ((Zlength (row_payload_2)) = (string_length (row_payload_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
.

Definition concatenate_entail_wit_13 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) (PreH17 : (0 <= (k + len ))) (PreH18 : ((k + len ) < total)) (PreH19 : ((k + len ) < INT_MAX)) (PreH20 : (0 < total)) (PreH21 : (total < INT_MAX)) (PreH22 : (rows_well_formed_28 rows strings_size_pre )) (PreH23 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH24 : (problem_28_pre_z rows )) (PreH25 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH26 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH27 : (valid_string row_payload_2 )) (PreH28 : (all_ascii row_payload_2 )) (PreH29 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH30 : ((string_length (row_payload_2)) < INT_MAX)) (PreH31 : ((Zlength (row_payload_2)) = len)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  EX (row_payload: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ ((k + len ) < INT_MAX) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = len) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len row_payload )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) (PreH17 : (0 <= (k + len ))) (PreH18 : ((k + len ) < total)) (PreH19 : ((k + len ) < INT_MAX)) (PreH20 : (0 < total)) (PreH21 : (total < INT_MAX)) (PreH22 : (rows_well_formed_28 rows strings_size_pre )) (PreH23 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH24 : (problem_28_pre_z rows )) (PreH25 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH26 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH27 : (valid_string row_payload_2 )) (PreH28 : (all_ascii row_payload_2 )) (PreH29 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH30 : ((string_length (row_payload_2)) < INT_MAX)) (PreH31 : ((Zlength (row_payload_2)) = len)) ,
  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_13_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) (PreH17 : (0 <= (k + len ))) (PreH18 : ((k + len ) < total)) (PreH19 : ((k + len ) < INT_MAX)) (PreH20 : (0 < total)) (PreH21 : (total < INT_MAX)) (PreH22 : (rows_well_formed_28 rows strings_size_pre )) (PreH23 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH24 : (problem_28_pre_z rows )) (PreH25 : (row_payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH26 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload_2)))) (PreH27 : (valid_string row_payload_2 )) (PreH28 : (all_ascii row_payload_2 )) (PreH29 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload_2)))) (PreH30 : ((string_length (row_payload_2)) < INT_MAX)) (PreH31 : ((Zlength (row_payload_2)) = len)) ,
  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_14 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 <= (k + len ))) (PreH17 : ((k + len ) < total)) (PreH18 : ((k + len ) < INT_MAX)) (PreH19 : (0 < total)) (PreH20 : (total < INT_MAX)) (PreH21 : (rows_well_formed_28 rows strings_size_pre )) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH23 : (problem_28_pre_z rows )) (PreH24 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH25 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH26 : (valid_string row_payload )) (PreH27 : (all_ascii row_payload )) (PreH28 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH29 : ((string_length (row_payload)) < INT_MAX)) (PreH30 : ((Zlength (row_payload)) = len)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len row_payload )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) ((i + 1 )))) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) (PreH17 : (0 <= (k + len ))) (PreH18 : ((k + len ) < total)) (PreH19 : ((k + len ) < INT_MAX)) (PreH20 : (0 < total)) (PreH21 : (total < INT_MAX)) (PreH22 : (rows_well_formed_28 rows strings_size_pre )) (PreH23 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH24 : (problem_28_pre_z rows )) (PreH25 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH26 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH27 : (valid_string row_payload )) (PreH28 : (all_ascii row_payload )) (PreH29 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH30 : ((string_length (row_payload)) < INT_MAX)) (PreH31 : ((Zlength (row_payload)) = len)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len row_payload )
|--
  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
).

Definition concatenate_entail_wit_14_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) (PreH17 : (0 <= (k + len ))) (PreH18 : ((k + len ) < total)) (PreH19 : ((k + len ) < INT_MAX)) (PreH20 : (0 < total)) (PreH21 : (total < INT_MAX)) (PreH22 : (rows_well_formed_28 rows strings_size_pre )) (PreH23 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH24 : (problem_28_pre_z rows )) (PreH25 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH26 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH27 : (valid_string row_payload )) (PreH28 : (all_ascii row_payload )) (PreH29 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH30 : ((string_length (row_payload)) < INT_MAX)) (PreH31 : ((Zlength (row_payload)) = len)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len row_payload )
|--
  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) ) ”
.

Definition concatenate_entail_wit_14_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH12 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) (PreH17 : (0 <= (k + len ))) (PreH18 : ((k + len ) < total)) (PreH19 : ((k + len ) < INT_MAX)) (PreH20 : (0 < total)) (PreH21 : (total < INT_MAX)) (PreH22 : (rows_well_formed_28 rows strings_size_pre )) (PreH23 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH24 : (problem_28_pre_z rows )) (PreH25 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH26 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH27 : (valid_string row_payload )) (PreH28 : (all_ascii row_payload )) (PreH29 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH30 : ((string_length (row_payload)) < INT_MAX)) (PreH31 : ((Zlength (row_payload)) = len)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len row_payload )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
.

Definition concatenate_entail_wit_15 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (copy_prefix_state_28 rows (i + 1 ) k out_l_2 )) (PreH10 : (out_l_2 = (concat_prefix_payload_28 (rows) ((i + 1 ))))) (PreH11 : (k = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) ((i + 1 )))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_entail_wit_16 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (strings_size_pre))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ (total = (k + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (problem_28_spec_z rows (concat_prefix_payload_28 (rows) (strings_size_pre)) ) ” 
  &&  “ (total = (k + 1 )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k (concat_prefix_payload_28 (rows) (strings_size_pre)) ) ” 
  &&  “ (out_l_2 = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
  &&  emp
).

Definition concatenate_entail_wit_16_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (problem_28_spec_z rows (concat_prefix_payload_28 (rows) (strings_size_pre)) ) ”
.

Definition concatenate_entail_wit_16_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (total = (k + 1 )) ”
.

Definition concatenate_entail_wit_16_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ”
.

Definition concatenate_entail_wit_16_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (copy_prefix_state_28 rows strings_size_pre k (concat_prefix_payload_28 (rows) (strings_size_pre)) ) ”
.

Definition concatenate_entail_wit_16_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (len0: Z) (len: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) (PreH15 : (0 < total)) (PreH16 : (total < INT_MAX)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (out_l_2 = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
.

Definition concatenate_entail_wit_17 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (out <> 0)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH8 : (out_l_2 = (concat_prefix_payload_28 (rows) (strings_size_pre)))) (PreH9 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH10 : (total = (k + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < total)) (PreH13 : (0 < total)) (PreH14 : (total < INT_MAX)) (PreH15 : (rows_well_formed_28 rows strings_size_pre )) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH17 : (problem_28_pre_z rows )) (PreH18 : (problem_28_spec_z rows out_l_2 )) ,
  (CharArray.full out (k + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (total = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (out <> 0)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (total_prefix_state_28 rows strings_size_pre total )) (PreH8 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH9 : (out_l_2 = (concat_prefix_payload_28 (rows) (strings_size_pre)))) (PreH10 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH11 : (total = (k + 1 ))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) (PreH19 : (problem_28_spec_z rows out_l_2 )) ,
  (CharArray.full out (k + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (k = (Zlength (out_l))) ” 
  &&  “ (total = ((Zlength (out_l)) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (k = (Zlength (out_l_2)))) (PreH7 : (total = ((Zlength (out_l_2)) + 1 ))) (PreH8 : (0 <= k)) (PreH9 : (k < total)) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (problem_28_spec_z rows out_l_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l_2)) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
.

Definition concatenate_partial_solve_wit_1_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows i total )) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH16 : (valid_string row_payload )) (PreH17 : (all_ascii row_payload )) (PreH18 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH19 : ((string_length (row_payload)) < INT_MAX)) (PreH20 : ((Zlength (row_payload)) = (string_length (row_payload)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows i total )) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH16 : (valid_string row_payload )) (PreH17 : (all_ascii row_payload )) (PreH18 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH19 : ((string_length (row_payload)) < INT_MAX)) (PreH20 : ((Zlength (row_payload)) = (string_length (row_payload)))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = (string_length (row_payload))) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_1 := concatenate_partial_solve_wit_1_pure -> concatenate_partial_solve_wit_1_aux.

Definition concatenate_partial_solve_wit_2_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out = 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (out = 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (copy_prefix_state_28 rows i k out_l )) (PreH10 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) (PreH19 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH21 : (valid_string row_payload )) (PreH22 : (all_ascii row_payload )) (PreH23 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH24 : ((string_length (row_payload)) < INT_MAX)) (PreH25 : ((Zlength (row_payload)) = (string_length (row_payload)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (copy_prefix_state_28 rows i k out_l )) (PreH10 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH18 : (problem_28_pre_z rows )) (PreH19 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH20 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH21 : (valid_string row_payload )) (PreH22 : (all_ascii row_payload )) (PreH23 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH24 : ((string_length (row_payload)) < INT_MAX)) (PreH25 : ((Zlength (row_payload)) = (string_length (row_payload)))) ,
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
  &&  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = (string_length (row_payload))) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 <= (k + len ))) (PreH17 : ((k + len ) < total)) (PreH18 : ((k + len ) < INT_MAX)) (PreH19 : (0 < total)) (PreH20 : (total < INT_MAX)) (PreH21 : (rows_well_formed_28 rows strings_size_pre )) (PreH22 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH23 : (problem_28_pre_z rows )) (PreH24 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH25 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH26 : (valid_string row_payload )) (PreH27 : (all_ascii row_payload )) (PreH28 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH29 : ((string_length (row_payload)) < INT_MAX)) (PreH30 : ((Zlength (row_payload)) = len)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len row_payload )
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_4_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (row_payload: (@list Z)) (i: Z) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 <= (k + len ))) (PreH17 : ((k + len ) < total)) (PreH18 : ((k + len ) < INT_MAX)) (PreH19 : (0 < total)) (PreH20 : (total < INT_MAX)) (PreH21 : (rows_well_formed_28 rows strings_size_pre )) (PreH22 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH23 : (problem_28_pre_z rows )) (PreH24 : (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH25 : ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload)))) (PreH26 : (valid_string row_payload )) (PreH27 : (all_ascii row_payload )) (PreH28 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload)))) (PreH29 : ((string_length (row_payload)) < INT_MAX)) (PreH30 : ((Zlength (row_payload)) = len)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len row_payload )
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ ((k + len ) < INT_MAX) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (row_payload = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (row_payload))) ” 
  &&  “ (valid_string row_payload ) ” 
  &&  “ (all_ascii row_payload ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) = (string_length (row_payload))) ” 
  &&  “ ((string_length (row_payload)) < INT_MAX) ” 
  &&  “ ((Zlength (row_payload)) = len) ”
  &&  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out (k + len ) total )
.

Definition concatenate_partial_solve_wit_4 := concatenate_partial_solve_wit_4_pure -> concatenate_partial_solve_wit_4_aux.

Definition concatenate_partial_solve_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out: Z) (len: Z) (len0: Z) (total: Z) (k: Z) (PreH1 : (out <> 0)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (copy_prefix_state_28 rows strings_size_pre k out_l )) (PreH8 : (out_l = (concat_prefix_payload_28 (rows) (strings_size_pre)))) (PreH9 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH10 : (total = (k + 1 ))) (PreH11 : (0 <= k)) (PreH12 : (k < total)) (PreH13 : (0 < total)) (PreH14 : (total < INT_MAX)) (PreH15 : (rows_well_formed_28 rows strings_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH17 : (problem_28_pre_z rows )) (PreH18 : (problem_28_spec_z rows out_l )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (out <> 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (strings_size_pre))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ (total = (k + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (problem_28_spec_z rows out_l ) ”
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
Axiom proof_of_concatenate_entail_wit_13 : concatenate_entail_wit_13.
Axiom proof_of_concatenate_entail_wit_14 : concatenate_entail_wit_14.
Axiom proof_of_concatenate_entail_wit_15 : concatenate_entail_wit_15.
Axiom proof_of_concatenate_entail_wit_16 : concatenate_entail_wit_16.
Axiom proof_of_concatenate_entail_wit_17 : concatenate_entail_wit_17.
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
