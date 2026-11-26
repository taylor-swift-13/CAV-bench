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
Require Import string_strategy_goal.
Require Import string_strategy_proof.
Require Import char_array_extra_strategy_goal.
Require Import char_array_extra_strategy_proof.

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
  ((( &( "dst" ) )) # Ptr  |->_)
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "dst" ) )) # Ptr  |-> 0)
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

Definition concatenate_safety_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
).

Definition concatenate_safety_wit_9_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + len0 ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_9_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (total + len0 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows (i + 1 ) total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (PreH1 : (total_prefix_state_28 rows strings_size_pre total )) (PreH2 : (rows_well_formed_28 rows strings_size_pre )) (PreH3 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH4 : (problem_28_pre_z rows )) (PreH5 : (copy_prefix_state_28 rows 0 0 (@nil Z) )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out 0 (@nil Z) )
  **  (CharArray.undef_seg out 0 total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (i: Z) (len: Z) (k: Z) (total: Z) (dst: Z) (out: Z) (retval: Z) (PreH1 : (retval = dst)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH6 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (0 <= k)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (0 <= total)) (PreH11 : ((k + len ) < total)) (PreH12 : (dst = (out + (k * sizeof(CHAR) ) ))) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (copy_prefix_state_28 rows i k out_l )) (PreH18 : ((Zlength (out_l)) = k)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur_v: Z) (len_v: Z) (dst_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (copy_prefix_state_28 rows (i + 1 ) k out_l )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_14 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_v: Z) (total_v: Z) (k_v: Z) (cur_v: Z) (len_v: Z) (len0_v: Z) (dst_v: Z) (PreH1 : (total_prefix_state_28 rows strings_size_pre total_v )) (PreH2 : (rows_well_formed_28 rows strings_size_pre )) (PreH3 : (problem_28_pre_z rows )) (PreH4 : (copy_prefix_state_28 rows strings_size_pre k_v out_l )) (PreH5 : (total_v = (k_v + 1 ))) ,
  ((( &( "out" ) )) # Ptr  |-> out_v)
  **  ((( &( "total" ) )) # Int  |-> total_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v total_v )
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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (dst: Z) (len: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (dst = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (dst: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (dst = 0)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (dst: Z) (len: Z) (k: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (dst = 0)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (dst = 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  TT && emp 
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 )) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  emp
).

Definition concatenate_entail_wit_3_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  TT && emp 
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 )) ”
.

Definition concatenate_entail_wit_3_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  TT && emp 
|--
  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_3_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  TT && emp 
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_3_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_3_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  TT && emp 
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (dst = 0)) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (total_prefix_state_28 rows i total )) ,
  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (dst = 0) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (dst = 0)) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (dst = 0)) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_4_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) (PreH7 : (len = 0)) (PreH8 : (dst = 0)) (PreH9 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH10 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH13 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
|--
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (dst = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total_prefix_state_28 rows (i + 1 ) (total + len0 ) ) ”
.

Definition concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (len0: Z) (total: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (total_prefix_state_28 rows i total )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total_prefix_state_28 rows (i + 1 ) total )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (dst = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) total ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (dst: Z) (len: Z) (k: Z) (out: Z) (i: Z) (len0_v: Z) (cur_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (len = 0)) (PreH7 : (dst = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (dst = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (dst: Z) (len: Z) (k: Z) (out: Z) (i: Z) (len0_v: Z) (cur_v: Z) (PreH1 : (len0_v <= INT_MAX)) (PreH2 : (len0_v >= INT_MIN)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (dst = 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
|--
  “ (total < INT_MAX) ” 
  &&  “ (0 < total) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ”
  &&  emp
).

Definition concatenate_entail_wit_7_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (dst: Z) (len: Z) (k: Z) (out: Z) (i: Z) (len0_v: Z) (cur_v: Z) (PreH1 : (len0_v <= INT_MAX)) (PreH2 : (len0_v >= INT_MIN)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (dst = 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
|--
  “ (total < INT_MAX) ”
.

Definition concatenate_entail_wit_7_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (dst: Z) (len: Z) (k: Z) (out: Z) (i: Z) (len0_v: Z) (cur_v: Z) (PreH1 : (len0_v <= INT_MAX)) (PreH2 : (len0_v >= INT_MIN)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (dst = 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
|--
  “ (0 < total) ”
.

Definition concatenate_entail_wit_7_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (dst: Z) (len: Z) (k: Z) (out: Z) (i: Z) (len0_v: Z) (cur_v: Z) (PreH1 : (len0_v <= INT_MAX)) (PreH2 : (len0_v >= INT_MIN)) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (dst = 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows i total )) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
|--
  “ (total_prefix_state_28 rows strings_size_pre total ) ”
.

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (out = 0)) (PreH3 : (k = 0)) (PreH4 : (len = 0)) (PreH5 : (dst = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total_prefix_state_28 rows strings_size_pre total )) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows 0 0 (@nil Z) ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full retval 0 (@nil Z) )
  **  (CharArray.undef_seg retval 0 total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (dst = 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (copy_prefix_state_28 rows 0 0 (@nil Z) ) ”
  &&  (CharArray.undef_full retval total )
).

Definition concatenate_entail_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (dst = 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  “ (copy_prefix_state_28 rows 0 0 (@nil Z) ) ”
.

Definition concatenate_entail_wit_8_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (retval: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len >= INT_MIN)) (PreH4 : (k >= INT_MIN)) (PreH5 : (retval <> 0)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (len = 0)) (PreH9 : (dst = 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH12 : (problem_28_pre_z rows )) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (0 < total)) (PreH15 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
|--
  (CharArray.undef_full retval total )
.

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (PreH1 : (total_prefix_state_28 rows strings_size_pre total )) (PreH2 : (rows_well_formed_28 rows strings_size_pre )) (PreH3 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH4 : (problem_28_pre_z rows )) (PreH5 : (copy_prefix_state_28 rows 0 0 (@nil Z) )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out 0 (@nil Z) )
  **  (CharArray.undef_seg out 0 total )
|--
  EX (k: Z)  (out_l: (@list Z))  (dst_v: Z)  (len_v: Z)  (cur_v: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows 0 k out_l ) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (PreH1 : (0 <= 0)) (PreH2 : (total_prefix_state_28 rows strings_size_pre total )) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (copy_prefix_state_28 rows 0 0 (@nil Z) )) ,
  (CharArray.full out 0 (@nil Z) )
  **  (CharArray.undef_seg out 0 total )
|--
  EX (k: Z)  (out_l: (@list Z))  (dst_v: Z)  (len_v: Z)  (cur_v: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows 0 k out_l ) ”
  &&  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
).

Definition concatenate_entail_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_ptr: Z)  (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (total_prefix_state_28 rows strings_size_pre total )) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_10_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (total_prefix_state_28 rows strings_size_pre total )) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 )) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 )) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  emp
).

Definition concatenate_entail_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 )) ”
.

Definition concatenate_entail_wit_11_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX) ”
.

Definition concatenate_entail_wit_11_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_11_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_11_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_12 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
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
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ ((out + ((k * sizeof(CHAR) ) * sizeof(CHAR) ) ) = (out + (k * sizeof(CHAR) ) )) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ ((Zlength (out_l)) = k) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full (out + ((k * sizeof(CHAR) ) * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((Zlength (out_l_2)) = k) ” 
  &&  “ ((k + retval ) < total) ” 
  &&  “ (0 <= total) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full (out + ((k * sizeof(CHAR) ) * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
).

Definition concatenate_entail_wit_12_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((Zlength (out_l_2)) = k) ”
.

Definition concatenate_entail_wit_12_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((k + retval ) < total) ”
.

Definition concatenate_entail_wit_12_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= total) ”
.

Definition concatenate_entail_wit_12_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (retval < INT_MAX) ”
.

Definition concatenate_entail_wit_12_split_goal_5 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_12_split_goal_6 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = retval) ”
.

Definition concatenate_entail_wit_12_split_goal_7 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_12_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH7 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH8 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH11 : (total_prefix_state_28 rows strings_size_pre total )) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out k total )
|--
  (CharArray.full row_ptr retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (retval * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.undef_full (out + ((k * sizeof(CHAR) ) * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
.

Definition concatenate_entail_wit_13 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (len: Z) (k: Z) (total: Z) (dst: Z) (out: Z) (retval: Z) (PreH1 : (retval = dst)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH6 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (0 <= k)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (0 <= total)) (PreH11 : ((k + len ) < total)) (PreH12 : (dst = (out + (k * sizeof(CHAR) ) ))) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH18 : ((Zlength (out_l_2)) = k)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l_2: (@list Z)) (i: Z) (len: Z) (k: Z) (total: Z) (dst: Z) (out: Z) (retval: Z) (PreH1 : (retval = dst)) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH6 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : (0 <= k)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (0 <= total)) (PreH11 : ((k + len ) < total)) (PreH12 : (dst = (out + (k * sizeof(CHAR) ) ))) (PreH13 : (total_prefix_state_28 rows strings_size_pre total )) (PreH14 : (rows_well_formed_28 rows strings_size_pre )) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH16 : (problem_28_pre_z rows )) (PreH17 : (copy_prefix_state_28 rows i k out_l_2 )) (PreH18 : ((Zlength (out_l_2)) = k)) ,
  (CharArray.full dst len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l_2 )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l )
).

Definition concatenate_entail_wit_14 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (total_prefix_state_28 rows strings_size_pre total )) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (copy_prefix_state_28 rows (i + 1 ) k out_l_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) k out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_entail_wit_15 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l: (@list Z))  (len0_v: Z) ,
  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l ) ” 
  &&  “ (total = (k + 1 )) ”
  &&  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_l_2: (@list Z)) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (total_prefix_state_28 rows strings_size_pre total )) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows i k out_l_2 )) ,
  TT && emp 
|--
  EX (len0_v: Z) ,
  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k out_l_2 ) ” 
  &&  “ (total = (k + 1 )) ”
  &&  ((( &( "len0" ) )) # Int  |-> len0_v)
).

Definition concatenate_entail_wit_16 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_v: Z) (total_v: Z) (k_v: Z) (PreH1 : (0 <= k_v)) (PreH2 : (total_prefix_state_28 rows strings_size_pre total_v )) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : (problem_28_pre_z rows )) (PreH5 : (copy_prefix_state_28 rows strings_size_pre k_v out_l_2 )) (PreH6 : (total_v = (k_v + 1 ))) ,
  (CharArray.full out_v (k_v + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out_v (k_v + 1 ) total_v )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out_v ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_v: Z) (total_v: Z) (k_v: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (strings_size_pre >= INT_MIN)) (PreH3 : (0 <= (k_v + 1 ))) (PreH4 : (0 <= k_v)) (PreH5 : (total_prefix_state_28 rows strings_size_pre total_v )) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (copy_prefix_state_28 rows strings_size_pre k_v out_l_2 )) (PreH9 : (total_v = (k_v + 1 ))) ,
  (CharArray.full out_v (k_v + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out_v ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_2: (@list Z)) (out_v: Z) (PreH1 : (problem_28_spec_z rows out_l_2 )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out_v ((Zlength (out_l_2)) + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out_v ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
.

Definition concatenate_partial_solve_wit_1_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (total_prefix_state_28 rows i total )) ,
  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len0_v <= INT_MAX)) (PreH7 : (total >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (len0_v >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (out = 0)) (PreH17 : (k = 0)) (PreH18 : (len = 0)) (PreH19 : (dst = 0)) (PreH20 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH22 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH23 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH24 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH25 : (rows_well_formed_28 rows strings_size_pre )) (PreH26 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH27 : (problem_28_pre_z rows )) (PreH28 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_1_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (len0_v: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len0_v <= INT_MAX)) (PreH7 : (total >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (len0_v >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (out = 0)) (PreH17 : (k = 0)) (PreH18 : (len = 0)) (PreH19 : (dst = 0)) (PreH20 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH21 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH22 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH23 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH24 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH25 : (rows_well_formed_28 rows strings_size_pre )) (PreH26 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH27 : (problem_28_pre_z rows )) (PreH28 : (total_prefix_state_28 rows i total )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (len = 0)) (PreH6 : (dst = 0)) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH8 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH10 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH11 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH14 : (problem_28_pre_z rows )) (PreH15 : (total_prefix_state_28 rows i total )) ,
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
  &&  “ (dst = 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_1 := concatenate_partial_solve_wit_1_pure -> concatenate_partial_solve_wit_1_aux.

Definition concatenate_partial_solve_wit_2_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (out = 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (dst = 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (len: Z) (dst: Z) (total: Z) (PreH1 : (out = 0)) (PreH2 : (k = 0)) (PreH3 : (len = 0)) (PreH4 : (dst = 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (dst = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (len_v: Z) (dst_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH5 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH6 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH7 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (copy_prefix_state_28 rows i k out_l )) ,
  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (len_v: Z) (dst_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (strings_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (len_v <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (total >= INT_MIN)) (PreH8 : (strings_size_pre >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (len_v >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= k)) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size_pre)) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH20 : (total_prefix_state_28 rows strings_size_pre total )) (PreH21 : (rows_well_formed_28 rows strings_size_pre )) (PreH22 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH23 : (problem_28_pre_z rows )) (PreH24 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_3_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (len_v: Z) (dst_v: Z) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (strings_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (len_v <= INT_MAX)) (PreH6 : (k >= INT_MIN)) (PreH7 : (total >= INT_MIN)) (PreH8 : (strings_size_pre >= INT_MIN)) (PreH9 : (i >= INT_MIN)) (PreH10 : (len_v >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= k)) (PreH13 : (0 <= i)) (PreH14 : (i < strings_size_pre)) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH16 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH17 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH18 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH19 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH20 : (total_prefix_state_28 rows strings_size_pre total )) (PreH21 : (rows_well_formed_28 rows strings_size_pre )) (PreH22 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH23 : (problem_28_pre_z rows )) (PreH24 : (copy_prefix_state_28 rows i k out_l )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "dst" ) )) # Ptr  |-> dst_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (i: Z) (total: Z) (k: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH5 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH6 : ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX)) (PreH7 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH8 : (total_prefix_state_28 rows strings_size_pre total )) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) (PreH12 : (copy_prefix_state_28 rows i k out_l )) ,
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
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = ((row_len_z_28 ((Znth (i) (rows) ((@nil Z))))) + 1 )) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ”
  &&  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (i: Z) (len: Z) (k: Z) (total: Z) (dst: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH5 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH6 : (0 <= k)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (0 <= total)) (PreH10 : ((k + len ) < total)) (PreH11 : (dst = (out + (k * sizeof(CHAR) ) ))) (PreH12 : (total_prefix_state_28 rows strings_size_pre total )) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (copy_prefix_state_28 rows i k out_l )) (PreH17 : ((Zlength (out_l)) = k)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "dst" ) )) # Ptr  |-> dst)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full dst len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_4_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out_l: (@list Z)) (i: Z) (len: Z) (k: Z) (total: Z) (dst: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len)) (PreH5 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH6 : (0 <= k)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (0 <= total)) (PreH10 : ((k + len ) < total)) (PreH11 : (dst = (out + (k * sizeof(CHAR) ) ))) (PreH12 : (total_prefix_state_28 rows strings_size_pre total )) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH15 : (problem_28_pre_z rows )) (PreH16 : (copy_prefix_state_28 rows i k out_l )) (PreH17 : ((Zlength (out_l)) = k)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_full dst len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= total) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (dst = (out + (k * sizeof(CHAR) ) )) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l ) ” 
  &&  “ ((Zlength (out_l)) = k) ”
  &&  (CharArray.undef_full dst len )
  **  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (((row_ptr + (len * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (CharArray.full out k out_l )
  **  (CharArray.undef_seg out (k + len ) total )
.

Definition concatenate_partial_solve_wit_4 := concatenate_partial_solve_wit_4_pure -> concatenate_partial_solve_wit_4_aux.

Definition concatenate_partial_solve_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (out_v: Z) (total_v: Z) (k_v: Z) (PreH1 : (total_prefix_state_28 rows strings_size_pre total_v )) (PreH2 : (rows_well_formed_28 rows strings_size_pre )) (PreH3 : (problem_28_pre_z rows )) (PreH4 : (copy_prefix_state_28 rows strings_size_pre k_v out_l )) (PreH5 : (total_v = (k_v + 1 ))) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out_v k_v out_l )
  **  (CharArray.undef_seg out_v k_v total_v )
|--
  “ (0 <= k_v) ” 
  &&  “ (total_prefix_state_28 rows strings_size_pre total_v ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (copy_prefix_state_28 rows strings_size_pre k_v out_l ) ” 
  &&  “ (total_v = (k_v + 1 )) ”
  &&  (((out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out_v k_v k_v total_v )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out_v k_v out_l )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.
Include char_array_extra_Strategy_Correct.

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
