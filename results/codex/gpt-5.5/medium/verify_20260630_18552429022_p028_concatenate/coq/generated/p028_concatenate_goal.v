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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len_v: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len_v: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
).

Definition concatenate_safety_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len_v: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((total + len0 ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len_v: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (total + len0 )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (len_v: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (total_prefix_state_28 rows (i + 1 ) total )) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (len_v: Z) (len0_v: Z) (cur_v: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.undef_full retval total )
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
).

Definition concatenate_safety_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  “ ((k + len ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_11_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur_v: Z) (len0_v: Z) (len_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (copy_prefix_state_28 rows (i + 1 ) k out_l )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur_v: Z) (len0_v: Z) (len_v: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (total_prefix_state_28 rows strings_size_pre total )) (PreH2 : (copy_prefix_state_28 rows strings_size_pre k out_l )) (PreH3 : (problem_28_spec_z rows out_l )) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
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
  &&  “ (total_prefix_state_28 rows 0 1 ) ” 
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (total_prefix_state_28 rows i total )) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
.

Definition concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (total_prefix_state_28 rows (i + 1 ) total )) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_rest: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows 0 k out_l ) ” 
  &&  “ (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full retval k out_l )
  **  (CharArray.undef_full (retval + (k * sizeof(CHAR) ) ) (total - k ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full retval total )
|--
  EX (out_rest: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows 0 k (@nil Z) ) ” 
  &&  “ (total = (((Zlength ((@nil Z))) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharArray.undef_full (retval + (k * sizeof(CHAR) ) ) (total - k ) )
).

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_rest_2: (@list Z)) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH6 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest_2)) ) + 1 ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (row_ptr: Z)  (out_rest: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_rest_2: (@list Z)) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (total_prefix_state_28 rows strings_size_pre total )) (PreH6 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH7 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest_2)) ) + 1 ))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (out_rest: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_2 ) ” 
  &&  “ (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
).

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_rest_2: (@list Z)) (row_ptr: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH5 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest_2)) ) + 1 ))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (out_rest: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_rest_2: (@list Z)) (row_ptr: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH6 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest_2)) ) + 1 ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (out_rest: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_2 ) ” 
  &&  “ (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
).

Definition concatenate_entail_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_rest_2: (@list Z)) (row_ptr: Z) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH8 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest_2)) ) + 1 ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (out_rest: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_full (out + ((k + retval ) * sizeof(CHAR) ) ) ((total - k ) - retval ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_rest_2: (@list Z)) (row_ptr: Z) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (total_prefix_state_28 rows strings_size_pre total )) (PreH7 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH8 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest_2)) ) + 1 ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (out_rest: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_2 ) ” 
  &&  “ (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_full (out + ((k + retval ) * sizeof(CHAR) ) ) ((total - k ) - retval ) )
).

Definition concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_rest_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH12 : (total_prefix_state_28 rows strings_size_pre total )) (PreH13 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH14 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest_2)) ) + 1 ))) (PreH15 : (rows_well_formed_28 rows strings_size_pre )) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH17 : (problem_28_pre_z rows )) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  EX (out_rest: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_rest_2: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH12 : (total_prefix_state_28 rows strings_size_pre total )) (PreH13 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH14 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest_2)) ) + 1 ))) (PreH15 : (rows_well_formed_28 rows strings_size_pre )) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH17 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  EX (out_rest: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_2 ) ” 
  &&  “ (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
).

Definition concatenate_entail_wit_12 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH11 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) (total - (k + len ) ) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH13 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 ))) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) (total - (k + len ) ) )
).

Definition concatenate_entail_wit_13 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (copy_prefix_state_28 rows (i + 1 ) k out_l_2 )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (out_rest: (@list Z))  (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) k out_l ) ” 
  &&  “ (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (copy_prefix_state_28 rows (i + 1 ) k out_l_2 )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (out_rest: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) k out_l_2 ) ” 
  &&  “ (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
).

Definition concatenate_entail_wit_14 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_rest: (@list Z)) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH6 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (out_l: (@list Z)) ,
  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ (problem_28_spec_z rows out_l ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (out_rest: (@list Z)) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH6 : (total = (((Zlength (out_l_2)) + (Zlength (out_rest)) ) + 1 ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  EX (x: Z) ,
  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l_2 ) ” 
  &&  “ (problem_28_spec_z rows out_l_2 ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |-> x)
).

Definition concatenate_entail_wit_15 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (out: Z) (PreH1 : (total_prefix_state_28 rows strings_size_pre total )) (PreH2 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH3 : (problem_28_spec_z rows out_l_2 )) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (((out + (k * sizeof(CHAR) ) )) # Char  |-> 0)
|--
  EX (out_l: (@list Z)) ,
  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ (problem_28_spec_z rows out_l ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (total_prefix_state_28 rows strings_size_pre total )) (PreH3 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH4 : (problem_28_spec_z rows out_l_2 )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) ,
  (CharArray.full out k out_l_2 )
  **  (((out + (k * sizeof(CHAR) ) )) # Char  |-> 0)
|--
  EX (out_l: (@list Z)) ,
  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ (problem_28_spec_z rows out_l ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (total: Z) (k: Z) (out: Z) (PreH1 : (total_prefix_state_28 rows strings_size_pre total )) (PreH2 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH3 : (problem_28_spec_z rows out_l_2 )) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l_2)) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
.

Definition concatenate_partial_solve_wit_1_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len0_v: Z) (len_v: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (total_prefix_state_28 rows i total )) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len0_v: Z) (len_v: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (total >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (len0_v >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (out = 0)) (PreH17 : (k = 0)) (PreH18 : (total_prefix_state_28 rows i total )) (PreH19 : (rows_well_formed_28 rows strings_size_pre )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH21 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_1_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len0_v: Z) (len_v: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (total >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (len0_v >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (out = 0)) (PreH17 : (k = 0)) (PreH18 : (total_prefix_state_28 rows i total )) (PreH19 : (rows_well_formed_28 rows strings_size_pre )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH21 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_partial_solve_wit_1_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len0_v: Z) (len_v: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (total >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (len0_v >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (out = 0)) (PreH17 : (k = 0)) (PreH18 : (total_prefix_state_28 rows i total )) (PreH19 : (rows_well_formed_28 rows strings_size_pre )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH21 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (total_prefix_state_28 rows i total )) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_1 := concatenate_partial_solve_wit_1_pure -> concatenate_partial_solve_wit_1_aux.

Definition concatenate_partial_solve_wit_2_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (len_v: Z) (len0_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (len_v: Z) (len0_v: Z) (cur_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (len_v >= INT_MIN)) (PreH9 : (len0_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (out = 0)) (PreH15 : (k = 0)) (PreH16 : (total_prefix_state_28 rows i total )) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_2_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (len_v: Z) (len0_v: Z) (cur_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (len_v >= INT_MIN)) (PreH9 : (len0_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (out = 0)) (PreH15 : (k = 0)) (PreH16 : (total_prefix_state_28 rows i total )) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ”
.

Definition concatenate_partial_solve_wit_2_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (len_v: Z) (len0_v: Z) (cur_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (len_v >= INT_MIN)) (PreH9 : (len0_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (out = 0)) (PreH15 : (k = 0)) (PreH16 : (total_prefix_state_28 rows i total )) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total_prefix_state_28 rows i total )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ” 
  &&  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (len_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (copy_prefix_state_28 rows i k out_l )) (PreH5 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (len_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (total >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (len0_v >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= k)) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (total_prefix_state_28 rows strings_size_pre total )) (PreH18 : (copy_prefix_state_28 rows i k out_l )) (PreH19 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_3_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (len_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (total >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (len0_v >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= k)) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (total_prefix_state_28 rows strings_size_pre total )) (PreH18 : (copy_prefix_state_28 rows i k out_l )) (PreH19 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_partial_solve_wit_3_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (len_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (len_v <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (k >= INT_MIN)) (PreH8 : (total >= INT_MIN)) (PreH9 : (len_v >= INT_MIN)) (PreH10 : (len0_v >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= k)) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (total_prefix_state_28 rows strings_size_pre total )) (PreH18 : (copy_prefix_state_28 rows i k out_l )) (PreH19 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (copy_prefix_state_28 rows i k out_l )) (PreH5 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) (total - k ) )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (len0_v: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_4_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_rest: (@list Z)) (row_ptr: Z) (i: Z) (len: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (copy_prefix_state_28 rows i k out_l )) (PreH11 : (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (total = (((Zlength (out_l)) + (Zlength (out_rest)) ) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + ((k + len ) * sizeof(CHAR) ) ) ((total - k ) - len ) )
.

Definition concatenate_partial_solve_wit_4 := concatenate_partial_solve_wit_4_pure -> concatenate_partial_solve_wit_4_aux.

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
Axiom proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Axiom proof_of_concatenate_partial_solve_wit_1_pure : concatenate_partial_solve_wit_1_pure.
Axiom proof_of_concatenate_partial_solve_wit_1 : concatenate_partial_solve_wit_1.
Axiom proof_of_concatenate_partial_solve_wit_2_pure : concatenate_partial_solve_wit_2_pure.
Axiom proof_of_concatenate_partial_solve_wit_2 : concatenate_partial_solve_wit_2.
Axiom proof_of_concatenate_partial_solve_wit_3_pure : concatenate_partial_solve_wit_3_pure.
Axiom proof_of_concatenate_partial_solve_wit_3 : concatenate_partial_solve_wit_3.
Axiom proof_of_concatenate_partial_solve_wit_4_pure : concatenate_partial_solve_wit_4_pure.
Axiom proof_of_concatenate_partial_solve_wit_4 : concatenate_partial_solve_wit_4.

End VC_Correct.
