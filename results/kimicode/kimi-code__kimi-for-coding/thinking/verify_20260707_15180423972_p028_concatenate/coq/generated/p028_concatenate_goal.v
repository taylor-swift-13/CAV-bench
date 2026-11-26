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
forall (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (cur = 0)) (PreH2 : (len = 0)) (PreH3 : (len0 = 0)) (PreH4 : (k = 0)) (PreH5 : (out = 0)) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH7 : (0 <= total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "strings" ) )) # Ptr  |-> strings)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_8 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (len0 = (row_len_z_28 (row)))) (PreH6 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH7 : (0 <= (total + len0 ))) (PreH8 : ((total + len0 ) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_v: Z) (len0_v: Z) (i: Z) (out: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH6 : (0 <= total)) (PreH7 : (total < INT_MAX)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (cur = 0)) (PreH2 : (len = 0)) (PreH3 : (len0 = 0)) (PreH4 : (k = 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (out_l = (concat_prefix_payload_28 (rows) (0)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix: (@list Z)) (payload: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (payload = (row_payload_z_28 (row)))) (PreH7 : (len = (Zlength (payload)))) (PreH8 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_prefix) (payload)) )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : ((k + len ) <= total)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l_prefix) (payload)) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_prefix: (@list Z)) (cur_v: Z) (len_v: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (copy_prefix_state_28 rows (i + 1 ) k out_l_prefix )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 <= k)) (PreH8 : (k < total)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z) (cur_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_entail_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 < INT_MAX) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ”
  &&  emp
).

Definition concatenate_entail_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ”
.

Definition concatenate_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (cur = 0)) (PreH2 : (len = 0)) (PreH3 : (len0 = 0)) (PreH4 : (k = 0)) (PreH5 : (out = 0)) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH7 : (0 <= total)) (PreH8 : (total < INT_MAX)) (PreH9 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size)
  **  ((( &( "strings" ) )) # Ptr  |-> strings)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (total_prefix_state_28 rows 0 total ) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total < INT_MAX) ”
  &&  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (cur = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = 0)) (PreH8 : (k = 0)) (PreH9 : (out = 0)) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH11 : (0 <= total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  “ (total_prefix_state_28 rows 0 total ) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size = strings_size_pre) ” 
  &&  “ (strings = strings_pre) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (cur = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = 0)) (PreH8 : (k = 0)) (PreH9 : (out = 0)) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH11 : (0 <= total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  “ (total_prefix_state_28 rows 0 total ) ”
.

Definition concatenate_entail_wit_2_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (cur = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = 0)) (PreH8 : (k = 0)) (PreH9 : (out = 0)) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH11 : (0 <= total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  “ (rows_well_formed_28 rows strings_size_pre ) ”
.

Definition concatenate_entail_wit_2_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (cur = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = 0)) (PreH8 : (k = 0)) (PreH9 : (out = 0)) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH11 : (0 <= total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  “ (0 <= strings_size_pre) ”
.

Definition concatenate_entail_wit_2_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (cur = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = 0)) (PreH8 : (k = 0)) (PreH9 : (out = 0)) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH11 : (0 <= total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  “ (strings_size = strings_size_pre) ”
.

Definition concatenate_entail_wit_2_split_goal_5 := 
forall (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (cur = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = 0)) (PreH8 : (k = 0)) (PreH9 : (out = 0)) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH11 : (0 <= total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  “ (strings = strings_pre) ”
.

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (strings_size: Z) (strings: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (cur = 0)) (PreH6 : (len = 0)) (PreH7 : (len0 = 0)) (PreH8 : (k = 0)) (PreH9 : (out = 0)) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (0)) ))) (PreH11 : (0 <= total)) (PreH12 : (total < INT_MAX)) (PreH13 : (rows_well_formed_28 rows strings_size )) ,
  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings strings_size rows )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  EX (row: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
).

Definition concatenate_entail_wit_3_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition concatenate_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (i: Z) (total: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_28 (row_2)) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (row: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (retval = (row_len_z_28 (row))) ” 
  &&  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (0 <= (total + retval )) ” 
  &&  “ ((total + retval ) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (i: Z) (total: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ ((total + retval ) < INT_MAX) ” 
  &&  “ (0 <= (total + retval )) ” 
  &&  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (i: Z) (total: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ ((total + retval ) < INT_MAX) ”
.

Definition concatenate_entail_wit_4_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (i: Z) (total: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ (0 <= (total + retval )) ”
.

Definition concatenate_entail_wit_4_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (i: Z) (total: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ”
.

Definition concatenate_entail_wit_4_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (i: Z) (total: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_4_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (i: Z) (total: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (total_prefix_state_28 rows i total )) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (len0: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (len0 = (row_len_z_28 (row)))) (PreH6 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH7 : (0 <= (total + len0 ))) (PreH8 : ((total + len0 ) < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
|--
  EX (out: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (0 <= (total + len0 )) ” 
  &&  “ ((total + len0 ) < INT_MAX) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (len0: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (len0 = (row_len_z_28 (row)))) (PreH7 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH8 : (0 <= (total + len0 ))) (PreH9 : ((total + len0 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row)))) + 1 ) (c_string ((row_payload_z_28 (row)))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (len0: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (len0 = (row_len_z_28 (row)))) (PreH7 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH8 : (0 <= (total + len0 ))) (PreH9 : ((total + len0 ) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row)))) + 1 ) (c_string ((row_payload_z_28 (row)))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  ((( &( "out" ) )) # Ptr  |-> 0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_6 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len0_v: Z) (i: Z) (out: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH6 : (0 <= total)) (PreH7 : (total < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= len0_v) ” 
  &&  “ (len0_v < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (total_prefix_state_28 rows (i + 1 ) total ) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0_v: Z) (i: Z) (out: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH6 : (0 <= total)) (PreH7 : (total < INT_MAX)) ,
  TT && emp 
|--
  “ (total_prefix_state_28 rows (i + 1 ) total ) ” 
  &&  “ (len0_v < INT_MAX) ” 
  &&  “ (0 <= len0_v) ”
  &&  emp
).

Definition concatenate_entail_wit_6_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH6 : (0 <= total)) (PreH7 : (total < INT_MAX)) ,
  TT && emp 
|--
  “ (total_prefix_state_28 rows (i + 1 ) total ) ”
.

Definition concatenate_entail_wit_6_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0_v: Z) (i: Z) (out: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH6 : (0 <= total)) (PreH7 : (total < INT_MAX)) ,
  TT && emp 
|--
  “ (len0_v < INT_MAX) ”
.

Definition concatenate_entail_wit_6_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0_v: Z) (i: Z) (out: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH6 : (0 <= total)) (PreH7 : (total < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= len0_v) ”
.

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (cur_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z))  (k: Z)  (len: Z) ,
  “ (cur_v = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (len0 = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (out_l = (concat_prefix_payload_28 (rows) (0))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ”
  &&  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full retval 0 out_l )
  **  (CharArray.undef_seg retval 0 total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (cur_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ ((@nil Z) = (concat_prefix_payload_28 (rows) (0))) ” 
  &&  “ (len0 = 0) ” 
  &&  “ (cur_v = 0) ”
  &&  (CharArray.undef_full retval total )
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
).

Definition concatenate_entail_wit_7_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ”
.

Definition concatenate_entail_wit_7_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  “ ((@nil Z) = (concat_prefix_payload_28 (rows) (0))) ”
.

Definition concatenate_entail_wit_7_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  “ (len0 = 0) ”
.

Definition concatenate_entail_wit_7_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (cur_v: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  “ (cur_v = 0) ”
.

Definition concatenate_entail_wit_7_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (0 <= i)) (PreH6 : (i <= strings_size_pre)) (PreH7 : (out = 0)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : (total_prefix_state_28 rows i total )) (PreH10 : (0 <= total)) (PreH11 : (total < INT_MAX)) ,
  (CharArray.undef_full retval total )
|--
  (CharArray.undef_full retval total )
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
.

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (cur = 0)) (PreH2 : (len = 0)) (PreH3 : (len0 = 0)) (PreH4 : (k = 0)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (out_l = (concat_prefix_payload_28 (rows) (0)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (0 <= total)) (PreH9 : (total < INT_MAX)) (PreH10 : (0 <= len0)) (PreH11 : (len0 < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 total )
|--
  EX (out_l_prefix: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows 0 k out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= 0)) (PreH2 : (cur = 0)) (PreH3 : (len = 0)) (PreH4 : (len0 = 0)) (PreH5 : (k = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (out_l = (concat_prefix_payload_28 (rows) (0)))) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= len0)) (PreH12 : (len0 < INT_MAX)) ,
  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 total )
|--
  “ (k < total) ” 
  &&  “ (copy_prefix_state_28 rows 0 k (@nil Z) ) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= strings_size_pre) ”
  &&  (CharArray.undef_full out total )
).

Definition concatenate_entail_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= 0)) (PreH2 : (cur = 0)) (PreH3 : (len = 0)) (PreH4 : (len0 = 0)) (PreH5 : (k = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (out_l = (concat_prefix_payload_28 (rows) (0)))) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= len0)) (PreH12 : (len0 < INT_MAX)) ,
  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 total )
|--
  “ (k < total) ”
.

Definition concatenate_entail_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= 0)) (PreH2 : (cur = 0)) (PreH3 : (len = 0)) (PreH4 : (len0 = 0)) (PreH5 : (k = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (out_l = (concat_prefix_payload_28 (rows) (0)))) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= len0)) (PreH12 : (len0 < INT_MAX)) ,
  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 total )
|--
  “ (copy_prefix_state_28 rows 0 k (@nil Z) ) ”
.

Definition concatenate_entail_wit_8_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= 0)) (PreH2 : (cur = 0)) (PreH3 : (len = 0)) (PreH4 : (len0 = 0)) (PreH5 : (k = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (out_l = (concat_prefix_payload_28 (rows) (0)))) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= len0)) (PreH12 : (len0 < INT_MAX)) ,
  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 total )
|--
  “ (out <> 0) ”
.

Definition concatenate_entail_wit_8_split_goal_4 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= 0)) (PreH2 : (cur = 0)) (PreH3 : (len = 0)) (PreH4 : (len0 = 0)) (PreH5 : (k = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (out_l = (concat_prefix_payload_28 (rows) (0)))) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= len0)) (PreH12 : (len0 < INT_MAX)) ,
  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 total )
|--
  “ (0 <= strings_size_pre) ”
.

Definition concatenate_entail_wit_8_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l: (@list Z)) (cur: Z) (len: Z) (len0: Z) (k: Z) (total: Z) (out: Z) (PreH1 : (0 <= 0)) (PreH2 : (cur = 0)) (PreH3 : (len = 0)) (PreH4 : (len0 = 0)) (PreH5 : (k = 0)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (out_l = (concat_prefix_payload_28 (rows) (0)))) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) (PreH11 : (0 <= len0)) (PreH12 : (len0 < INT_MAX)) ,
  (CharArray.full out 0 out_l )
  **  (CharArray.undef_seg out 0 total )
|--
  (CharArray.undef_full out total )
.

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix_2: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH12 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharArray.full out k out_l_prefix_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l_prefix: (@list Z))  (row: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix_2: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (out <> 0)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  ((( &( "len0" ) )) # Int  |-> len0)
|--
  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
).

Definition concatenate_entail_wit_9_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix_2: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (out <> 0)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  ((( &( "len0" ) )) # Int  |-> len0)
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition concatenate_entail_wit_9_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix_2: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len0 >= INT_MIN)) (PreH3 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH4 : (i < strings_size_pre)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (0 <= len0)) (PreH8 : (len0 < INT_MAX)) (PreH9 : (0 <= i)) (PreH10 : (i <= strings_size_pre)) (PreH11 : (out <> 0)) (PreH12 : (rows_well_formed_28 rows strings_size_pre )) (PreH13 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH14 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH15 : (0 <= k)) (PreH16 : (k < total)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  ((( &( "len0" ) )) # Int  |-> len0)
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
.

Definition concatenate_entail_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_28 (row_2)) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_prefix_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l_prefix: (@list Z))  (row: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_prefix ) ” 
  &&  “ (retval = (row_len_z_28 (row))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_10_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ (retval < INT_MAX) ”
.

Definition concatenate_entail_wit_10_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_10_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_entail_wit_10_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 (row_2)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH7 : (len = (row_len_z_28 (row_2)))) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 <= k)) (PreH10 : (k < total)) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row_2)) )
  **  (CharArray.full out k out_l_prefix_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l_prefix: (@list Z))  (payload: (@list Z))  (row: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (payload = (row_payload_z_28 (row))) ” 
  &&  “ (len = (row_len_z_28 (row))) ” 
  &&  “ (len = (Zlength (payload))) ” 
  &&  “ (all_ascii payload ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH8 : (len = (row_len_z_28 (row_2)))) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
).

Definition concatenate_entail_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH8 : (len = (row_len_z_28 (row_2)))) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_11_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH8 : (len = (row_len_z_28 (row_2)))) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_entail_wit_11_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (i: Z) (out: Z) (k: Z) (len: Z) (total: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_28 (row_2)))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH8 : (len = (row_len_z_28 (row_2)))) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : (k < total)) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row_2)))) + 1 ) (c_string ((row_payload_z_28 (row_2)))) )
  **  (CharArray.undef_seg out k total )
|--
  (CharArray.full row_ptr len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
.

Definition concatenate_entail_wit_12 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (payload_2 = (row_payload_z_28 (row_2)))) (PreH9 : (len = (row_len_z_28 (row_2)))) (PreH10 : (len = (Zlength (payload_2)))) (PreH11 : (all_ascii payload_2 )) (PreH12 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len payload_2 )
  **  (CharArray.full row_ptr len payload_2 )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l_prefix_2 )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  EX (out_l_prefix: (@list Z))  (payload: (@list Z))  (row: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (payload = (row_payload_z_28 (row))) ” 
  &&  “ (len = (Zlength (payload))) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_prefix) (payload)) ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + len ) <= total) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l_prefix) (payload)) )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row_2: (@list Z)) (out_l_prefix_2: (@list Z)) (payload_2: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row_2 = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (payload_2 = (row_payload_z_28 (row_2)))) (PreH9 : (len = (row_len_z_28 (row_2)))) (PreH10 : (len = (Zlength (payload_2)))) (PreH11 : (all_ascii payload_2 )) (PreH12 : (copy_prefix_state_28 rows i k out_l_prefix_2 )) (PreH13 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH14 : (0 <= k)) (PreH15 : (k < total)) (PreH16 : (0 <= len)) (PreH17 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len payload_2 )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l_prefix_2 )
|--
  EX (out_l_prefix: (@list Z)) ,
  “ (payload_2 = (row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (len = (Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_prefix) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + len ) <= total) ”
  &&  (CharArray.full (row_ptr + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l_prefix) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_13 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix_2: (@list Z)) (payload: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (payload = (row_payload_z_28 (row)))) (PreH7 : (len = (Zlength (payload)))) (PreH8 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_prefix_2) (payload)) )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 <= k)) (PreH11 : ((k + len ) <= total)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + len ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app (out_l_prefix_2) (payload)) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  EX (out_l_prefix: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) (k + len ) out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) < total) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out (k + len ) out_l_prefix )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix_2: (@list Z)) (payload: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (PreH1 : (0 <= 1)) (PreH2 : (0 <= len)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (payload = (row_payload_z_28 (row)))) (PreH9 : (len = (Zlength (payload)))) (PreH10 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_prefix_2) (payload)) )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : ((k + len ) <= total)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + len ) 1 (cons (0) ((@nil Z))) )
|--
  “ ((k + len ) < total) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_13_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix_2: (@list Z)) (payload: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (PreH1 : (0 <= 1)) (PreH2 : (0 <= len)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (payload = (row_payload_z_28 (row)))) (PreH9 : (len = (Zlength (payload)))) (PreH10 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_prefix_2) (payload)) )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : ((k + len ) <= total)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + len ) 1 (cons (0) ((@nil Z))) )
|--
  “ ((k + len ) < total) ”
.

Definition concatenate_entail_wit_13_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix_2: (@list Z)) (payload: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (PreH1 : (0 <= 1)) (PreH2 : (0 <= len)) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (payload = (row_payload_z_28 (row)))) (PreH9 : (len = (Zlength (payload)))) (PreH10 : (copy_prefix_state_28 rows (i + 1 ) (k + len ) (app (out_l_prefix_2) (payload)) )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : ((k + len ) <= total)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + len ) 1 (cons (0) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_14 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out_l_prefix_2: (@list Z)) (len_v: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (copy_prefix_state_28 rows (i + 1 ) k out_l_prefix_2 )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 <= k)) (PreH8 : (k < total)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_prefix_2 )
  **  (CharArray.undef_seg out k total )
|--
  EX (out_l_prefix: (@list Z))  (len0: Z) ,
  “ (0 <= len_v) ” 
  &&  “ (len_v < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) k out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ”
  &&  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out_l_prefix_2: (@list Z)) (len_v: Z) (i: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (0 <= (i + 1 ))) (PreH2 : ((i + 1 ) <= strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (copy_prefix_state_28 rows (i + 1 ) k out_l_prefix_2 )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 <= k)) (PreH8 : (k < total)) ,
  TT && emp 
|--
  EX (len0: Z) ,
  “ (0 <= len_v) ” 
  &&  “ (len_v < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows (i + 1 ) k out_l_prefix_2 ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ”
  &&  ((( &( "len0" ) )) # Int  |-> len0)
).

Definition concatenate_return_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) ,
  (CharArray.full out (k + 1 ) (app (out_l_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (0 <= i)) (PreH8 : (i <= strings_size_pre)) (PreH9 : (out <> 0)) (PreH10 : (rows_well_formed_28 rows strings_size_pre )) (PreH11 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH12 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH13 : (0 <= k)) (PreH14 : (k < total)) ,
  (CharArray.full out (k + 1 ) (app (out_l_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_partial_solve_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z)  __default__List_Z (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= len0)) (PreH3 : (len0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (total_prefix_state_28 rows i total )) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total < INT_MAX) ”
  &&  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
.

Definition concatenate_partial_solve_wit_2_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (total: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (total_prefix_state_28 rows i total )) (PreH6 : (0 <= total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
|--
  “ ((string_length ((row_payload_z_28 (row)))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 (row)) ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (total: Z) (len0: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (strings_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (len0 >= INT_MIN)) (PreH6 : (total >= INT_MIN)) (PreH7 : (strings_size_pre >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i < strings_size_pre)) (PreH12 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (0 <= total)) (PreH16 : (total < INT_MAX)) (PreH17 : (0 <= len0)) (PreH18 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row)))) + 1 ) (c_string ((row_payload_z_28 (row)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_28 (row)) ) ” 
  &&  “ ((string_length ((row_payload_z_28 (row)))) < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_2_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (total: Z) (len0: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (strings_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (len0 >= INT_MIN)) (PreH6 : (total >= INT_MIN)) (PreH7 : (strings_size_pre >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i < strings_size_pre)) (PreH12 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (0 <= total)) (PreH16 : (total < INT_MAX)) (PreH17 : (0 <= len0)) (PreH18 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row)))) + 1 ) (c_string ((row_payload_z_28 (row)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (valid_string (row_payload_z_28 (row)) ) ”
.

Definition concatenate_partial_solve_wit_2_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (total: Z) (len0: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (strings_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (len0 >= INT_MIN)) (PreH6 : (total >= INT_MIN)) (PreH7 : (strings_size_pre >= INT_MIN)) (PreH8 : (i >= INT_MIN)) (PreH9 : (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 ))) (PreH10 : (0 <= i)) (PreH11 : (i < strings_size_pre)) (PreH12 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (0 <= total)) (PreH16 : (total < INT_MAX)) (PreH17 : (0 <= len0)) (PreH18 : (len0 < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row)))) + 1 ) (c_string ((row_payload_z_28 (row)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_28 (row)))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (i: Z) (total: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (total_prefix_state_28 rows i total )) (PreH6 : (0 <= total)) (PreH7 : (total < INT_MAX)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
|--
  “ ((string_length ((row_payload_z_28 (row)))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 (row)) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_28 (row)) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (cur_v: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= len0)) (PreH3 : (len0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (total_prefix_state_28 rows i total )) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (cur_v: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (strings_size_pre <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (total >= INT_MIN)) (PreH5 : (strings_size_pre >= INT_MIN)) (PreH6 : (len0 >= INT_MIN)) (PreH7 : (i >= strings_size_pre)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= strings_size_pre)) (PreH12 : (out = 0)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (0 <= total)) (PreH16 : (total < INT_MAX)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ”
).

Definition concatenate_partial_solve_wit_3_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (cur_v: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (strings_size_pre <= INT_MAX)) (PreH3 : (len0 <= INT_MAX)) (PreH4 : (total >= INT_MIN)) (PreH5 : (strings_size_pre >= INT_MIN)) (PreH6 : (len0 >= INT_MIN)) (PreH7 : (i >= strings_size_pre)) (PreH8 : (0 <= len0)) (PreH9 : (len0 < INT_MAX)) (PreH10 : (0 <= i)) (PreH11 : (i <= strings_size_pre)) (PreH12 : (out = 0)) (PreH13 : (rows_well_formed_28 rows strings_size_pre )) (PreH14 : (total_prefix_state_28 rows i total )) (PreH15 : (0 <= total)) (PreH16 : (total < INT_MAX)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ”
.

Definition concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (i: Z) (len0: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= len0)) (PreH3 : (len0 < INT_MAX)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : (total_prefix_state_28 rows i total )) (PreH9 : (0 <= total)) (PreH10 : (total < INT_MAX)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ” 
  &&  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (total_prefix_state_28 rows i total ) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total < INT_MAX) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z)  __default__List_Z (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ”
  &&  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_5_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (0 <= k)) (PreH9 : (k < total)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  “ ((string_length ((row_payload_z_28 (row)))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 (row)) ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len >= INT_MIN)) (PreH7 : (total >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i < strings_size_pre)) (PreH14 : (out <> 0)) (PreH15 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH18 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH19 : (0 <= k)) (PreH20 : (k < total)) (PreH21 : (0 <= len)) (PreH22 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row)))) + 1 ) (c_string ((row_payload_z_28 (row)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 (row)) ) ” 
  &&  “ ((string_length ((row_payload_z_28 (row)))) < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_5_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len >= INT_MIN)) (PreH7 : (total >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i < strings_size_pre)) (PreH14 : (out <> 0)) (PreH15 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH18 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH19 : (0 <= k)) (PreH20 : (k < total)) (PreH21 : (0 <= len)) (PreH22 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row)))) + 1 ) (c_string ((row_payload_z_28 (row)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 (row)) ) ”
.

Definition concatenate_partial_solve_wit_5_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (total <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len >= INT_MIN)) (PreH7 : (total >= INT_MIN)) (PreH8 : (k >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i < strings_size_pre)) (PreH14 : (out <> 0)) (PreH15 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH16 : (rows_well_formed_28 rows strings_size_pre )) (PreH17 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH18 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH19 : (0 <= k)) (PreH20 : (k < total)) (PreH21 : (0 <= len)) (PreH22 : (len < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 (row)))) + 1 ) (c_string ((row_payload_z_28 (row)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  “ ((string_length ((row_payload_z_28 (row)))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_5_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix: (@list Z)) (i: Z) (out: Z) (k: Z) (total: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (0 <= k)) (PreH9 : (k < total)) (PreH10 : (0 <= len)) (PreH11 : (len < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_28 (row)) )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  “ ((string_length ((row_payload_z_28 (row)))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 (row)) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 (row)))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_28 (row)) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_5 := concatenate_partial_solve_wit_5_pure -> concatenate_partial_solve_wit_5_aux.

Definition concatenate_partial_solve_wit_6_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix: (@list Z)) (payload: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (payload = (row_payload_z_28 (row)))) (PreH7 : (len = (row_len_z_28 (row)))) (PreH8 : (len = (Zlength (payload)))) (PreH9 : (all_ascii payload )) (PreH10 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (all_ascii payload ) ” 
  &&  “ ((Zlength (payload)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_6_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (row: (@list Z)) (out_l_prefix: (@list Z)) (payload: (@list Z)) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (row = (Znth (i) (rows) ((@nil Z))))) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : (payload = (row_payload_z_28 (row)))) (PreH7 : (len = (row_len_z_28 (row)))) (PreH8 : (len = (Zlength (payload)))) (PreH9 : (all_ascii payload )) (PreH10 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) (PreH14 : (0 <= len)) (PreH15 : (len < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr len payload )
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (all_ascii payload ) ” 
  &&  “ ((Zlength (payload)) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (row = (Znth (i) (rows) ((@nil Z)))) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (payload = (row_payload_z_28 (row))) ” 
  &&  “ (len = (row_len_z_28 (row))) ” 
  &&  “ (len = (Zlength (payload))) ” 
  &&  “ (all_ascii payload ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.full row_ptr len payload )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full (row_ptr + (len * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out (k + len ) total )
.

Definition concatenate_partial_solve_wit_6 := concatenate_partial_solve_wit_6_pure -> concatenate_partial_solve_wit_6_aux.

Definition concatenate_partial_solve_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (k: Z) (out_l_prefix: (@list Z)) (out: Z) (i: Z) (len0: Z) (len: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (0 <= i)) (PreH7 : (i <= strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : (copy_prefix_state_28 rows i k out_l_prefix )) (PreH11 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH12 : (0 <= k)) (PreH13 : (k < total)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_prefix )
  **  (CharArray.undef_seg out k total )
|--
  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (copy_prefix_state_28 rows i k out_l_prefix ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < total) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out k out_l_prefix )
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
