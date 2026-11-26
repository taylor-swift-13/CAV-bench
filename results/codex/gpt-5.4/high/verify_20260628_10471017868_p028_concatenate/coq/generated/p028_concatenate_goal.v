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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((total + len0_v ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0_v )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((total + len0_v ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0_v )) ”
).

Definition concatenate_safety_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((total + len0_v ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (total + len0_v )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> (total + len0_v ))
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (len_v: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full out total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (dst_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH8 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((k + len ) < total)) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH8 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((k + len ) < total)) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> (k + len ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len_v: Z) (len0_v: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (k < total)) (PreH3 : (total = (k + 1 ))) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (problem_28_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k (k + 1 ) )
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
).

Definition concatenate_entail_wit_2_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_2_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_2_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_2_split_goal_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
.

Definition concatenate_entail_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) (total + len0_v ) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0_v ) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0_v ) ) ”
.

Definition concatenate_entail_wit_4_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) (PreH11 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (retval <> 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full retval total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharArray.undef_full retval total )
|--
  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ”
  &&  (CharArray.undef_full retval total )
).

Definition concatenate_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharArray.undef_full retval total )
|--
  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ”
.

Definition concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharArray.undef_full retval total )
|--
  (CharArray.undef_full retval total )
.

Definition concatenate_entail_wit_6 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full out total )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (0))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (0)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) ,
  (CharArray.undef_full out total )
|--
  “ (k = (concat_prefix_len_28 (rows) (0))) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ ((concat_prefix_payload_28 (rows) (0)) = (@nil Z)) ”
  &&  (CharArray.undef_full (out + k ) (total - k ) )
).

Definition concatenate_entail_wit_6_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) ,
  (CharArray.undef_full out total )
|--
  “ (k = (concat_prefix_len_28 (rows) (0))) ”
.

Definition concatenate_entail_wit_6_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) ,
  (CharArray.undef_full out total )
|--
  “ (0 <= strings_size_pre) ”
.

Definition concatenate_entail_wit_6_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) ,
  (CharArray.undef_full out total )
|--
  “ ((concat_prefix_payload_28 (rows) (0)) = (@nil Z)) ”
.

Definition concatenate_entail_wit_6_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = 0)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) ,
  (CharArray.undef_full out total )
|--
  (CharArray.undef_full (out + k ) (total - k ) )
.

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (len0_v: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (len0_v: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
).

Definition concatenate_entail_wit_7_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_7_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_7_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_7_split_goal_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_7_split_goal_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (len0_v: Z) (i: Z)  __default__List_Z (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_7_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= k)) (PreH2 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (CharArray.undef_full (out + k ) (total - k ) )
.

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ ((out + (k * sizeof(CHAR) ) ) = (out + k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (cur_v + retval ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_full ((out + (k * sizeof(CHAR) ) ) + retval ) (total - (k + retval ) ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ (0 <= retval) ”
  &&  (CharArray.full cur_v retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (cur_v + retval ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_full ((out + (k * sizeof(CHAR) ) ) + retval ) (total - (k + retval ) ) )
).

Definition concatenate_entail_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ”
.

Definition concatenate_entail_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ ((k + retval ) < total) ”
.

Definition concatenate_entail_wit_8_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_8_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH11 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH12 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharArray.full cur_v ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  (CharArray.full cur_v retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (cur_v + retval ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_full ((out + (k * sizeof(CHAR) ) ) + retval ) (total - (k + retval ) ) )
.

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (dst_v: Z) (len0_v: Z) (out: Z) (k: Z) (i: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = dst_v)) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (dst_v = (out + k ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : ((k + len ) < total)) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) ,
  (CharArray.full dst_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full (cur_v + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (dst_v + len ) (total - (k + len ) ) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (dst_v: Z) (len0_v: Z) (out: Z) (k: Z) (i: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = dst_v)) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (dst_v = (out + k ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : ((k + len ) < total)) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) ,
  (CharArray.full dst_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (cur_v + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (dst_v + len ) (total - (k + len ) ) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
  &&  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
).

Definition concatenate_entail_wit_9_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (dst_v: Z) (len0_v: Z) (out: Z) (k: Z) (i: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = dst_v)) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (dst_v = (out + k ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : ((k + len ) < total)) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) ,
  (CharArray.full dst_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (cur_v + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (dst_v + len ) (total - (k + len ) ) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_9_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (dst_v: Z) (len0_v: Z) (out: Z) (k: Z) (i: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = dst_v)) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (dst_v = (out + k ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (out <> 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) (PreH16 : ((k + len ) < total)) (PreH17 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH18 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH20 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) ,
  (CharArray.full dst_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (cur_v + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (dst_v + len ) (total - (k + len ) ) )
|--
  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
.

Definition concatenate_entail_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH8 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : ((k + len ) < total)) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH13 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_full (out + (k + len ) ) (total - (k + len ) ) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((k + len ) < total)) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH14 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
|--
  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + (k + len ) ) (total - (k + len ) ) )
).

Definition concatenate_entail_wit_10_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((k + len ) < total)) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH14 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
|--
  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ”
.

Definition concatenate_entail_wit_10_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) (PreH12 : ((k + len ) < total)) (PreH13 : ((Znth (i) (rows) ((@nil Z))) = (app ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))))) (PreH14 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_full ((out + k ) + len ) (total - (k + len ) ) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + (k + len ) ) (total - (k + len ) ) )
.

Definition concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (total = (k + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k (k + 1 ) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (total = (k + 1 )) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((concat_prefix_payload_28 (rows) (i)) = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
  &&  (CharArray.undef_seg out k (k + 1 ) )
).

Definition concatenate_entail_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (total = (k + 1 )) ”
.

Definition concatenate_entail_wit_11_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (k < total) ”
.

Definition concatenate_entail_wit_11_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (0 <= k) ”
.

Definition concatenate_entail_wit_11_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ ((concat_prefix_payload_28 (rows) (i)) = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
.

Definition concatenate_entail_wit_11_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharArray.undef_full (out + k ) (total - k ) )
|--
  (CharArray.undef_seg out k (k + 1 ) )
.

Definition concatenate_return_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (k < total)) (PreH3 : (total = (k + 1 ))) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (problem_28_pre_z rows )) ,
  (CharArray.full out (k + 1 ) (app ((concat_prefix_payload_28 (rows) (strings_size_pre))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) (k + 1 ) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (k < total)) (PreH4 : (total = (k + 1 ))) (PreH5 : (out <> 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (problem_28_pre_z rows )) ,
  (CharArray.full out (k + 1 ) (app ((concat_prefix_payload_28 (rows) (strings_size_pre))) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_partial_solve_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
.

Definition concatenate_partial_solve_wit_2_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (len0_v: Z) (cur_v: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (len0_v: Z) (cur_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (len >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len0_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (out = 0)) (PreH15 : (k = 0)) (PreH16 : (len = 0)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (total_prefix_state_28 rows i total )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_3_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (len0_v: Z) (cur_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (len >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len0_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (out = 0)) (PreH15 : (k = 0)) (PreH16 : (len = 0)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (total_prefix_state_28 rows i total )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ”
.

Definition concatenate_partial_solve_wit_3_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (len0_v: Z) (cur_v: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (len0_v <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (len >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len0_v >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= strings_size_pre)) (PreH12 : (0 <= i)) (PreH13 : (i <= strings_size_pre)) (PreH14 : (out = 0)) (PreH15 : (k = 0)) (PreH16 : (len = 0)) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (total_prefix_state_28 rows i total )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ” 
  &&  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  EX (row_ptr: Z) ,
  “ (0 <= k) ” 
  &&  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ”
  &&  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
.

Definition concatenate_partial_solve_wit_5_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH8 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH9 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_5_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH8 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH9 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string cur_v (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + k ) (total - k ) )
.

Definition concatenate_partial_solve_wit_5 := concatenate_partial_solve_wit_5_pure -> concatenate_partial_solve_wit_5_aux.

Definition concatenate_partial_solve_wit_6_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (dst_v: Z) (len0_v: Z) (out: Z) (k: Z) (i: Z) (total: Z) (len: Z) (PreH1 : (dst_v = (out + k ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((k + len ) < total)) (PreH14 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (cur_v + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full dst_v len )
  **  (CharArray.undef_full (dst_v + len ) (total - (k + len ) ) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_6_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (dst_v: Z) (len0_v: Z) (out: Z) (k: Z) (i: Z) (total: Z) (len: Z) (PreH1 : (dst_v = (out + k ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ))) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) (PreH13 : ((k + len ) < total)) (PreH14 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full cur_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (cur_v + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full dst_v len )
  **  (CharArray.undef_full (dst_v + len ) (total - (k + len ) ) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (dst_v = (out + k )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = ((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (len0_v = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ”
  &&  (CharArray.undef_full dst_v len )
  **  (CharArray.full cur_v len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_v rows )
  **  (CharArray.full (cur_v + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (dst_v + len ) (total - (k + len ) ) )
.

Definition concatenate_partial_solve_wit_6 := concatenate_partial_solve_wit_6_pure -> concatenate_partial_solve_wit_6_aux.

Definition concatenate_partial_solve_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (k < total)) (PreH3 : (total = (k + 1 ))) (PreH4 : (out <> 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k (k + 1 ) )
|--
  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (total = (k + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k (k + 1 ) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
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
Axiom proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Axiom proof_of_concatenate_partial_solve_wit_1 : concatenate_partial_solve_wit_1.
Axiom proof_of_concatenate_partial_solve_wit_2_pure : concatenate_partial_solve_wit_2_pure.
Axiom proof_of_concatenate_partial_solve_wit_2 : concatenate_partial_solve_wit_2.
Axiom proof_of_concatenate_partial_solve_wit_3_pure : concatenate_partial_solve_wit_3_pure.
Axiom proof_of_concatenate_partial_solve_wit_3 : concatenate_partial_solve_wit_3.
Axiom proof_of_concatenate_partial_solve_wit_4 : concatenate_partial_solve_wit_4.
Axiom proof_of_concatenate_partial_solve_wit_5_pure : concatenate_partial_solve_wit_5_pure.
Axiom proof_of_concatenate_partial_solve_wit_5 : concatenate_partial_solve_wit_5.
Axiom proof_of_concatenate_partial_solve_wit_6_pure : concatenate_partial_solve_wit_6_pure.
Axiom proof_of_concatenate_partial_solve_wit_6 : concatenate_partial_solve_wit_6.
Axiom proof_of_concatenate_partial_solve_wit_7 : concatenate_partial_solve_wit_7.

End VC_Correct.
