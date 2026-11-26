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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
).

Definition concatenate_safety_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((total + len0 ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((INT_MIN) <= (total + len0 )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (total_prefix_state_28 rows (i + 1 ) total )) (PreH12 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.undef_full retval total )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
forall (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (retval = dst)) (PreH2 : (dst = (out + k ))) (PreH3 : (0 <= k)) (PreH4 : ((k + len ) < INT_MAX)) (PreH5 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH6 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k < total)) (PreH5 : (0 < total)) (PreH6 : (total < INT_MAX)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (out <> 0)) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH15 : (copy_prefix_state_28 rows (i + 1 ) k out_l )) (PreH16 : (out_l = (concat_prefix_payload_28 (rows) ((i + 1 ))))) (PreH17 : (k = (Zlength (out_l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (k: Z) (total: Z) (cur: Z) (len0: Z) (len: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (k < total)) (PreH3 : (0 < total)) (PreH4 : (total < INT_MAX)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out <> 0)) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (copy_prefix_state_28 rows strings_size_pre k out_l )) (PreH13 : (out_l = (concat_prefix_payload_28 (rows) (strings_size_pre)))) (PreH14 : (k = (Zlength (out_l)))) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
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
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows 0 1 ) ” 
  &&  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ” 
  &&  “ (total_prefix_state_28 rows 0 1 ) ”
  &&  emp
).

Definition concatenate_entail_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ”
.

Definition concatenate_entail_wit_1_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (total_prefix_state_28 rows 0 1 ) ”
.

Definition concatenate_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (total_prefix_state_28 rows i total )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (total_prefix_state_28 rows i total )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (total_prefix_state_28 rows i total )) (PreH12 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_3_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_3_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_3_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_3_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ”
.

Definition concatenate_entail_wit_3_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH18 : (total_prefix_state_28 rows i total )) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH18 : (total_prefix_state_28 rows i total )) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH18 : (total_prefix_state_28 rows i total )) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_4_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH18 : (total_prefix_state_28 rows i total )) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_4_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH18 : (total_prefix_state_28 rows i total )) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ” 
  &&  “ ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) (PreH12 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (total_prefix_state_28 rows i total )) (PreH17 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "len0" ) )) # Int  |-> len0)
|--
  “ ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
  &&  emp
).

Definition concatenate_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) (PreH12 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (total_prefix_state_28 rows i total )) (PreH17 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "len0" ) )) # Int  |-> len0)
|--
  “ ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ”
.

Definition concatenate_entail_wit_5_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (total: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out = 0)) (PreH8 : (k = 0)) (PreH9 : (len = 0)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) (PreH12 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (total_prefix_state_28 rows i total )) (PreH17 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "len0" ) )) # Int  |-> len0)
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
.

Definition concatenate_entail_wit_6 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (total_prefix_state_28 rows (i + 1 ) total )) (PreH12 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (len0: Z)  (cur: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (total_prefix_state_28 rows (i + 1 ) total )) (PreH12 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) ,
  TT && emp 
|--
  EX (len0: Z)  (cur: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
).

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  TT && emp 
|--
  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ”
  &&  emp
).

Definition concatenate_entail_wit_7_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  TT && emp 
|--
  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ”
.

Definition concatenate_entail_wit_7_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (total_prefix_state_28 rows i total )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  TT && emp 
|--
  “ (total_prefix_state_28 rows strings_size_pre total ) ”
.

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows 0 k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (0))) ” 
  &&  “ (k = (Zlength (out_l))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full retval k out_l )
  **  (CharArray.undef_seg retval k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharArray.undef_full retval total )
|--
  “ (k = (Zlength ((@nil Z)))) ” 
  &&  “ ((@nil Z) = (concat_prefix_payload_28 (rows) (0))) ” 
  &&  “ (copy_prefix_state_28 rows 0 k (@nil Z) ) ” 
  &&  “ (0 < total) ” 
  &&  “ (k < total) ”
  &&  (CharArray.undef_full retval total )
).

Definition concatenate_entail_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharArray.undef_full retval total )
|--
  “ (k = (Zlength ((@nil Z)))) ”
.

Definition concatenate_entail_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharArray.undef_full retval total )
|--
  “ ((@nil Z) = (concat_prefix_payload_28 (rows) (0))) ”
.

Definition concatenate_entail_wit_8_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharArray.undef_full retval total )
|--
  “ (copy_prefix_state_28 rows 0 k (@nil Z) ) ”
.

Definition concatenate_entail_wit_8_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharArray.undef_full retval total )
|--
  “ (0 < total) ”
.

Definition concatenate_entail_wit_8_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharArray.undef_full retval total )
|--
  “ (k < total) ”
.

Definition concatenate_entail_wit_8_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharArray.undef_full retval total )
|--
  (CharArray.undef_full retval total )
.

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_ptr: Z)  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (Zlength (out_l))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (out <> 0)) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (total_prefix_state_28 rows strings_size_pre total )) (PreH16 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH18 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH19 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_9_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (out <> 0)) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH15 : (total_prefix_state_28 rows strings_size_pre total )) (PreH16 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH18 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH19 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k < total)) (PreH5 : (0 < total)) (PreH6 : (total < INT_MAX)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (out <> 0)) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH16 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH17 : (k = (Zlength (out_l_2)))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (Zlength (out_l))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_10_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_10_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_10_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_10_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ”
.

Definition concatenate_entail_wit_10_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_10_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (len0: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= k)) (PreH6 : (k < total)) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (0 <= strings_size_pre)) (PreH10 : (strings_size_pre <= 100)) (PreH11 : (out <> 0)) (PreH12 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH16 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH17 : (problem_28_pre_z rows )) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH20 : (total_prefix_state_28 rows strings_size_pre total )) (PreH21 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH22 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH23 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH24 : (k = (Zlength (out_l_2)))) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (Zlength (out_l))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + k ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
  **  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (len0: Z) (out: Z) (retval: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k < total)) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out <> 0)) (PreH14 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH22 : (total_prefix_state_28 rows strings_size_pre total )) (PreH23 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH24 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH25 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH26 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.undef_seg out k total )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
  **  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
).

Definition concatenate_entail_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (len0: Z) (out: Z) (retval: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k < total)) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out <> 0)) (PreH14 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH22 : (total_prefix_state_28 rows strings_size_pre total )) (PreH23 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH24 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH25 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH26 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.undef_seg out k total )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ”
.

Definition concatenate_entail_wit_11_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (len0: Z) (out: Z) (retval: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k < total)) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out <> 0)) (PreH14 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH22 : (total_prefix_state_28 rows strings_size_pre total )) (PreH23 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH24 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH25 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH26 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) < total) ”
.

Definition concatenate_entail_wit_11_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (len0: Z) (out: Z) (retval: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k < total)) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out <> 0)) (PreH14 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH22 : (total_prefix_state_28 rows strings_size_pre total )) (PreH23 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH24 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH25 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH26 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.undef_seg out k total )
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_11_split_goal_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (len0: Z) (out: Z) (retval: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k < total)) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out <> 0)) (PreH14 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH22 : (total_prefix_state_28 rows strings_size_pre total )) (PreH23 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH24 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH25 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH26 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_11_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (len0: Z) (out: Z) (retval: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k < total)) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out <> 0)) (PreH14 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH22 : (total_prefix_state_28 rows strings_size_pre total )) (PreH23 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH24 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH25 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH26 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.undef_seg out k total )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.undef_full (out + k ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
  **  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
.

Definition concatenate_entail_wit_12 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (i: Z) (k: Z) (total: Z) (len: Z) (out: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k < total)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : ((k + len ) < total)) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out <> 0)) (PreH14 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH15 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (total_prefix_state_28 rows strings_size_pre total )) (PreH20 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH21 : (copy_prefix_state_28 rows i k out_l )) (PreH22 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH23 : (k = (Zlength (out_l)))) ,
  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + k ) len )
  **  (CharArray.undef_seg out (k + len ) total )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= k) ” 
  &&  “ ((k + len ) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharArray.undef_full (out + k ) len )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (i: Z) (k: Z) (total: Z) (len: Z) (out: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (strings_size_pre >= INT_MIN)) (PreH4 : (total >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k < total)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : ((k + len ) < total)) (PreH13 : (0 < total)) (PreH14 : (total < INT_MAX)) (PreH15 : (0 <= strings_size_pre)) (PreH16 : (strings_size_pre <= 100)) (PreH17 : (out <> 0)) (PreH18 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (rows_well_formed_28 rows strings_size_pre )) (PreH22 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH23 : (total_prefix_state_28 rows strings_size_pre total )) (PreH24 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH25 : (copy_prefix_state_28 rows i k out_l )) (PreH26 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH27 : (k = (Zlength (out_l)))) ,
  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + k ) len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  (CharArray.undef_full (out + k ) len )
).

Definition concatenate_entail_wit_12_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (i: Z) (k: Z) (total: Z) (len: Z) (out: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (strings_size_pre >= INT_MIN)) (PreH4 : (total >= INT_MIN)) (PreH5 : (0 <= i)) (PreH6 : (i < strings_size_pre)) (PreH7 : (0 <= k)) (PreH8 : (k < total)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : ((k + len ) < total)) (PreH13 : (0 < total)) (PreH14 : (total < INT_MAX)) (PreH15 : (0 <= strings_size_pre)) (PreH16 : (strings_size_pre <= 100)) (PreH17 : (out <> 0)) (PreH18 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH19 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (rows_well_formed_28 rows strings_size_pre )) (PreH22 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH23 : (total_prefix_state_28 rows strings_size_pre total )) (PreH24 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH25 : (copy_prefix_state_28 rows i k out_l )) (PreH26 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH27 : (k = (Zlength (out_l)))) ,
  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + k ) len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  (CharArray.undef_full (out + k ) len )
.

Definition concatenate_entail_wit_13 := 
(
forall (rows: (@list (@list Z))) (k: Z) (len: Z) (i: Z) (out: Z) (cur: Z) (PreH1 : (0 <= k)) (PreH2 : ((k + len ) < INT_MAX)) (PreH3 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH4 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) ,
  (CharArray.undef_full (out + k ) len )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((out + (k * sizeof(CHAR) ) ) = (out + k )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + len ) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (rows: (@list (@list Z))) (k: Z) (len: Z) (i: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : ((k + len ) < INT_MAX)) (PreH3 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH4 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) ,
  (CharArray.undef_full (out + k ) len )
|--
  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
).

Definition concatenate_entail_wit_13_split_goal_spatial := 
forall (rows: (@list (@list Z))) (k: Z) (len: Z) (i: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : ((k + len ) < INT_MAX)) (PreH3 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH4 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) ,
  (CharArray.undef_full (out + k ) len )
|--
  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
.

Definition concatenate_entail_wit_14 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (retval = dst)) (PreH2 : (dst = (out + k ))) (PreH3 : (0 <= k)) (PreH4 : ((k + len ) < INT_MAX)) (PreH5 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH6 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  EX (out_l: (@list Z))  (total: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) ((i + 1 )))) ” 
  &&  “ ((k + len ) = (Zlength (out_l))) ”
  &&  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((k + len ) = (Zlength ((concat_prefix_payload_28 (rows) ((i + 1 )))))) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ) ) ” 
  &&  “ ((((concat_prefix_len_28 (rows) (0)) + 1 ) < INT_MAX) /\ (((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ) < INT_MAX)) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ ((1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ) < INT_MAX) ” 
  &&  “ (0 < (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ ((k + len ) < (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= i) ”
  &&  ((( &( "total" ) )) # Int  |-> (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_seg out (k + len ) (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ) )
).

Definition concatenate_entail_wit_14_split_goal_1 := 
forall (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((k + len ) = (Zlength ((concat_prefix_payload_28 (rows) ((i + 1 )))))) ”
.

Definition concatenate_entail_wit_14_split_goal_2 := 
forall (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) ) ”
.

Definition concatenate_entail_wit_14_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (total_prefix_state_28 rows strings_size_pre (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ) ) ”
.

Definition concatenate_entail_wit_14_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((((concat_prefix_len_28 (rows) (0)) + 1 ) < INT_MAX) /\ (((concat_prefix_len_28 (rows) (strings_size_pre)) + 1 ) < INT_MAX)) ”
.

Definition concatenate_entail_wit_14_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (rows_well_formed_28 rows strings_size_pre ) ”
.

Definition concatenate_entail_wit_14_split_goal_6 := 
forall (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (problem_28_pre_z rows ) ”
.

Definition concatenate_entail_wit_14_split_goal_7 := 
forall (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (out <> 0) ”
.

Definition concatenate_entail_wit_14_split_goal_8 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (strings_size_pre <= 100) ”
.

Definition concatenate_entail_wit_14_split_goal_9 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (0 <= strings_size_pre) ”
.

Definition concatenate_entail_wit_14_split_goal_10 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ) < INT_MAX) ”
.

Definition concatenate_entail_wit_14_split_goal_11 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (0 < (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ”
.

Definition concatenate_entail_wit_14_split_goal_12 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ ((k + len ) < (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ”
.

Definition concatenate_entail_wit_14_split_goal_13 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (i < strings_size_pre) ”
.

Definition concatenate_entail_wit_14_split_goal_14 := 
forall (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  “ (0 <= i) ”
.

Definition concatenate_entail_wit_14_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len >= INT_MIN)) (PreH3 : (retval = dst)) (PreH4 : (dst = (out + k ))) (PreH5 : (0 <= k)) (PreH6 : ((k + len ) < INT_MAX)) (PreH7 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
|--
  ((( &( "total" ) )) # Int  |-> (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_seg out (k + len ) (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ) )
.

Definition concatenate_entail_wit_15 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k < total)) (PreH5 : (0 < total)) (PreH6 : (total < INT_MAX)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (out <> 0)) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH15 : (copy_prefix_state_28 rows (i + 1 ) k out_l_2 )) (PreH16 : (out_l_2 = (concat_prefix_payload_28 (rows) ((i + 1 ))))) (PreH17 : (k = (Zlength (out_l_2)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z))  (len: Z)  (len0: Z)  (cur: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) ((i + 1 )))) ” 
  &&  “ (k = (Zlength (out_l))) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k < total)) (PreH5 : (0 < total)) (PreH6 : (total < INT_MAX)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (out <> 0)) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH15 : (copy_prefix_state_28 rows (i + 1 ) k out_l_2 )) (PreH16 : (out_l_2 = (concat_prefix_payload_28 (rows) ((i + 1 ))))) (PreH17 : (k = (Zlength (out_l_2)))) ,
  TT && emp 
|--
  EX (len: Z)  (len0: Z)  (cur: Z) ,
  “ (out_l_2 = (concat_prefix_payload_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) k (concat_prefix_payload_28 (rows) ((i + 1 ))) ) ” 
  &&  “ (k = (Zlength ((concat_prefix_payload_28 (rows) ((i + 1 )))))) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
).

Definition concatenate_entail_wit_16 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (strings_size_pre))) ” 
  &&  “ (k = (Zlength (out_l))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  TT && emp 
|--
  “ (k = (Zlength ((concat_prefix_payload_28 (rows) (strings_size_pre))))) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k (concat_prefix_payload_28 (rows) (strings_size_pre)) ) ” 
  &&  “ (out_l_2 = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
  &&  emp
).

Definition concatenate_entail_wit_16_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  TT && emp 
|--
  “ (k = (Zlength ((concat_prefix_payload_28 (rows) (strings_size_pre))))) ”
.

Definition concatenate_entail_wit_16_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  TT && emp 
|--
  “ (copy_prefix_state_28 rows strings_size_pre k (concat_prefix_payload_28 (rows) (strings_size_pre)) ) ”
.

Definition concatenate_entail_wit_16_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out: Z) (total: Z) (k: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= k)) (PreH5 : (k < total)) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= strings_size_pre)) (PreH9 : (strings_size_pre <= 100)) (PreH10 : (out <> 0)) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (total_prefix_state_28 rows strings_size_pre total )) (PreH15 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH16 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH17 : (out_l_2 = (concat_prefix_payload_28 (rows) (i)))) (PreH18 : (k = (Zlength (out_l_2)))) ,
  TT && emp 
|--
  “ (out_l_2 = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
.

Definition concatenate_return_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (k < total)) (PreH3 : (0 < total)) (PreH4 : (total < INT_MAX)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out <> 0)) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH13 : (out_l_2 = (concat_prefix_payload_28 (rows) (strings_size_pre)))) (PreH14 : (k = (Zlength (out_l_2)))) ,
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
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (k < total)) (PreH4 : (0 < total)) (PreH5 : (total < INT_MAX)) (PreH6 : (0 <= strings_size_pre)) (PreH7 : (strings_size_pre <= 100)) (PreH8 : (out <> 0)) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH13 : (copy_prefix_state_28 rows strings_size_pre k out_l_2 )) (PreH14 : (out_l_2 = (concat_prefix_payload_28 (rows) (strings_size_pre)))) (PreH15 : (k = (Zlength (out_l_2)))) ,
  (CharArray.full out (k + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_partial_solve_wit_1_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (total_prefix_state_28 rows i total )) (PreH17 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH9 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH13 : (problem_28_pre_z rows )) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (total_prefix_state_28 rows i total )) (PreH17 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) ,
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
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_1 := concatenate_partial_solve_wit_1_pure -> concatenate_partial_solve_wit_1_aux.

Definition concatenate_partial_solve_wit_2_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (len0 <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (len >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len0 >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out = 0)) (PreH14 : (k = 0)) (PreH15 : (len = 0)) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (total_prefix_state_28 rows strings_size_pre total )) (PreH20 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ”
).

Definition concatenate_partial_solve_wit_2_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (len0 <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (len >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (len0 >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (0 <= strings_size_pre)) (PreH12 : (strings_size_pre <= 100)) (PreH13 : (out = 0)) (PreH14 : (k = 0)) (PreH15 : (len = 0)) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (total_prefix_state_28 rows strings_size_pre total )) (PreH20 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (len0: Z) (len: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k < total)) (PreH5 : (0 < total)) (PreH6 : (total < INT_MAX)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (out <> 0)) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH18 : (total_prefix_state_28 rows strings_size_pre total )) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH20 : (copy_prefix_state_28 rows i k out_l )) (PreH21 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH22 : (k = (Zlength (out_l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (row_ptr: Z) (i: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= k)) (PreH4 : (k < total)) (PreH5 : (0 < total)) (PreH6 : (total < INT_MAX)) (PreH7 : (0 <= strings_size_pre)) (PreH8 : (strings_size_pre <= 100)) (PreH9 : (out <> 0)) (PreH10 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH13 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH14 : ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH18 : (total_prefix_state_28 rows strings_size_pre total )) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH20 : (copy_prefix_state_28 rows i k out_l )) (PreH21 : (out_l = (concat_prefix_payload_28 (rows) (i)))) (PreH22 : (k = (Zlength (out_l)))) ,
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
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (i))) ” 
  &&  “ (k = (Zlength (out_l))) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4_pure := 
forall (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (PreH1 : (dst = (out + k ))) (PreH2 : (0 <= k)) (PreH3 : ((k + len ) < INT_MAX)) (PreH4 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH5 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) ,
  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.undef_full dst len )
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_4_aux := 
forall (rows: (@list (@list Z))) (dst: Z) (out: Z) (k: Z) (len: Z) (i: Z) (cur: Z) (PreH1 : (dst = (out + k ))) (PreH2 : (0 <= k)) (PreH3 : ((k + len ) < INT_MAX)) (PreH4 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH5 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) ,
  (CharArray.undef_full dst len )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (dst = (out + k )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + len ) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharArray.undef_full dst len )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
.

Definition concatenate_partial_solve_wit_4 := concatenate_partial_solve_wit_4_pure -> concatenate_partial_solve_wit_4_aux.

Definition concatenate_partial_solve_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= k)) (PreH2 : (k < total)) (PreH3 : (0 < total)) (PreH4 : (total < INT_MAX)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (out <> 0)) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : (total_prefix_state_28 rows strings_size_pre total )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (copy_prefix_state_28 rows strings_size_pre k out_l )) (PreH13 : (out_l = (concat_prefix_payload_28 (rows) (strings_size_pre)))) (PreH14 : (k = (Zlength (out_l)))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (out <> 0) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (strings_size_pre))) ” 
  &&  “ (k = (Zlength (out_l))) ”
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
