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
forall (cur: Z) (len0: Z) (len: Z) (total: Z) (out: Z) (k: Z) (PreH1 : (cur = 0)) (PreH2 : (len0 = 0)) (PreH3 : (len = 0)) (PreH4 : (total = 1)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + retval )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + retval )) ”
).

Definition concatenate_safety_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + retval ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (total + retval )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> retval)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> (total + retval ))
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (l1: Z) (l0: Z) (c: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.undef_full retval total )
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> c)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
).

Definition concatenate_safety_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((k + len ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_11_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> (k + len ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (c: Z) (l0: Z) (l1: Z) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH3 : (total = (1 + k ))) (PreH4 : (k < total)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> c)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_entail_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (1 = 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ”
  &&  emp
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (strings_size_pre >= INT_MIN)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  TT && emp 
).

Definition concatenate_entail_wit_1_split_goal_emp := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (strings_size_pre >= INT_MIN)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  TT && emp 
.

Definition concatenate_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len0: Z) (len: Z) (total: Z) (out: Z) (k: Z) (PreH1 : (cur = 0)) (PreH2 : (len0 = 0)) (PreH3 : (len = 0)) (PreH4 : (total = 1)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) ,
  TT && emp 
|--
  EX (row_ptr: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (0)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre 0 row_ptr rows )
  **  (((strings_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur: Z) (len0: Z) (len: Z) (total: Z) (out: Z) (k: Z) (PreH1 : (cur = 0)) (PreH2 : (len0 = 0)) (PreH3 : (len = 0)) (PreH4 : (total = 1)) (PreH5 : (out = 0)) (PreH6 : (k = 0)) ,
  TT && emp 
|--
  EX (row_ptr: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (0)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre 0 row_ptr rows )
  **  (((strings_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_3_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre (i + 1 ) row_ptr rows )
  **  (((strings_pre + ((i + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth ((i + 1 )) (rows) ((@nil Z))))) (Znth ((i + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre (i + 1 ) row_ptr rows )
  **  (((strings_pre + ((i + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth ((i + 1 )) (rows) ((@nil Z))))) (Znth ((i + 1 )) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (total: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (0))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (k < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre 0 row_ptr rows )
  **  (((strings_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
  **  (CharArray.seg retval 0 k (concat_prefix_payload_28 (rows) (0)) )
  **  (CharArray.undef_seg retval k total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (total: Z) (k: Z) (out: Z) (i: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (i >= strings_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= strings_size_pre)) (PreH6 : (out = 0)) (PreH7 : (k = 0)) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr_2 rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (0))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (k < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharArray.undef_full retval total )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre 0 row_ptr rows )
  **  (((strings_pre + (0 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (0) (rows) ((@nil Z))))) (Znth (0) (rows) ((@nil Z))) )
  **  (CharArray.seg retval 0 k (concat_prefix_payload_28 (rows) (0)) )
).

Definition concatenate_entail_wit_6 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (k < total)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string row_ptr (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (k < total)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
).

Definition concatenate_entail_wit_6_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (k < total)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
.

Definition concatenate_entail_wit_7 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (0 <= i)) (PreH5 : (i < strings_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
  **  (CharArray.full cur retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (l0: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (l0 <= INT_MAX)) (PreH2 : (l0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
  &&  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
  **  (CharArray.full cur retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
).

Definition concatenate_entail_wit_7_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (l0: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (l0 <= INT_MAX)) (PreH2 : (l0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (retval < INT_MAX) ”
.

Definition concatenate_entail_wit_7_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (l0: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (l0 <= INT_MAX)) (PreH2 : (l0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_7_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (l0: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (l0 <= INT_MAX)) (PreH2 : (l0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_seg out k total )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_entail_wit_7_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (l0: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (l0 <= INT_MAX)) (PreH2 : (l0 >= INT_MIN)) (PreH3 : (retval = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH4 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH5 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= i)) (PreH7 : (i < strings_size_pre)) (PreH8 : (out <> 0)) (PreH9 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH11 : (rows_well_formed_28 rows strings_size_pre )) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH13 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.undef_seg out k total )
|--
  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) retval )
  **  (CharArray.undef_seg out (k + retval ) total )
  **  (CharArray.full cur retval (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
.

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  EX (row_ptr: Z)  (l0: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  ((( &( "len0" ) )) # Int  |-> l0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre (i + 1 ) row_ptr rows )
  **  (((strings_pre + ((i + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth ((i + 1 )) (rows) ((@nil Z))))) (Znth ((i + 1 )) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) (PreH11 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH12 : (0 <= len)) (PreH13 : (len < INT_MAX)) ,
  (CharArray.full (out + (k * sizeof(CHAR) ) ) len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
|--
  EX (row_ptr: Z)  (l0: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ ((k + len ) < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  ((( &( "len0" ) )) # Int  |-> l0)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre (i + 1 ) row_ptr rows )
  **  (((strings_pre + ((i + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth ((i + 1 )) (rows) ((@nil Z))))) (Znth ((i + 1 )) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
).

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (k < total)) (PreH8 : (rows_well_formed_28 rows strings_size_pre )) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH10 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ (total = (1 + k )) ” 
  &&  “ (k < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (k < total)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total = (1 + k )) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ ((concat_prefix_payload_28 (rows) (i)) = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_9_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (k < total)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total = (1 + k )) ”
.

Definition concatenate_entail_wit_9_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (k < total)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ”
.

Definition concatenate_entail_wit_9_split_goal_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (k < total)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((concat_prefix_payload_28 (rows) (i)) = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
.

Definition concatenate_entail_wit_9_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (i >= strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (k < total)) (PreH9 : (rows_well_formed_28 rows strings_size_pre )) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH11 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_return_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH3 : (total = (1 + k ))) (PreH4 : (k < total)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  (CharArray.seg out 0 (k + 1 ) (app ((concat_prefix_payload_28 (rows) (strings_size_pre))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH3 : (total = (1 + k ))) (PreH4 : (k < total)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  (CharArray.seg out 0 (k + 1 ) (app ((concat_prefix_payload_28 (rows) (strings_size_pre))) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_partial_solve_wit_1_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (l1 <= INT_MAX)) (PreH3 : (l0 <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (total >= INT_MIN)) (PreH8 : (l1 >= INT_MIN)) (PreH9 : (l0 >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (out = 0)) (PreH18 : (k = 0)) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_1_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (l1 <= INT_MAX)) (PreH3 : (l0 <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (total >= INT_MIN)) (PreH8 : (l1 >= INT_MIN)) (PreH9 : (l0 >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (out = 0)) (PreH18 : (k = 0)) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_partial_solve_wit_1_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (l1 <= INT_MAX)) (PreH3 : (l0 <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (total >= INT_MIN)) (PreH8 : (l1 >= INT_MIN)) (PreH9 : (l0 >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (out = 0)) (PreH18 : (k = 0)) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out = 0)) (PreH4 : (k = 0)) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_partial_solve_wit_1 := concatenate_partial_solve_wit_1_pure -> concatenate_partial_solve_wit_1_aux.

Definition concatenate_partial_solve_wit_2_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (l1: Z) (l0: Z) (c: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> c)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (l1: Z) (l0: Z) (c: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (l1 <= INT_MAX)) (PreH3 : (l0 <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (l1 >= INT_MIN)) (PreH8 : (l0 >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (i >= strings_size_pre)) (PreH13 : (0 <= i)) (PreH14 : (i <= strings_size_pre)) (PreH15 : (out = 0)) (PreH16 : (k = 0)) (PreH17 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> c)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_2_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (l1: Z) (l0: Z) (c: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (l1 <= INT_MAX)) (PreH3 : (l0 <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (l1 >= INT_MIN)) (PreH8 : (l0 >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (i >= strings_size_pre)) (PreH13 : (0 <= i)) (PreH14 : (i <= strings_size_pre)) (PreH15 : (out = 0)) (PreH16 : (k = 0)) (PreH17 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> c)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total > 0) ”
.

Definition concatenate_partial_solve_wit_2_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (l1: Z) (l0: Z) (c: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (l1 <= INT_MAX)) (PreH3 : (l0 <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (l1 >= INT_MIN)) (PreH8 : (l0 >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (strings_size_pre >= INT_MIN)) (PreH11 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH12 : (i >= strings_size_pre)) (PreH13 : (0 <= i)) (PreH14 : (i <= strings_size_pre)) (PreH15 : (out = 0)) (PreH16 : (k = 0)) (PreH17 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "cur" ) )) # Ptr  |-> c)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (total: Z) (k: Z) (out: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (out = 0)) (PreH5 : (k = 0)) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (total < INT_MAX) ” 
  &&  “ (total > 0) ” 
  &&  “ (0 <= (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (i >= strings_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= strings_size_pre) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (l1 <= INT_MAX)) (PreH2 : (l0 <= INT_MAX)) (PreH3 : (total <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (l1 >= INT_MIN)) (PreH8 : (l0 >= INT_MIN)) (PreH9 : (total >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (out <> 0)) (PreH18 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
).

Definition concatenate_partial_solve_wit_3_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (l1 <= INT_MAX)) (PreH2 : (l0 <= INT_MAX)) (PreH3 : (total <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (l1 >= INT_MIN)) (PreH8 : (l0 >= INT_MIN)) (PreH9 : (total >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (out <> 0)) (PreH18 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition concatenate_partial_solve_wit_3_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (l0: Z) (l1: Z) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (l1 <= INT_MAX)) (PreH2 : (l0 <= INT_MAX)) (PreH3 : (total <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (l1 >= INT_MIN)) (PreH8 : (l0 >= INT_MIN)) (PreH9 : (total >= INT_MIN)) (PreH10 : (k >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ))) (PreH14 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= i)) (PreH16 : (i < strings_size_pre)) (PreH17 : (out <> 0)) (PreH18 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH19 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH20 : (rows_well_formed_28 rows strings_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH22 : (problem_28_pre_z rows )) ,
  (CharArray.full cur ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> l0)
  **  ((( &( "len" ) )) # Int  |-> l1)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (store_string cur (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= i)) (PreH12 : (i < strings_size_pre)) (PreH13 : (out <> 0)) (PreH14 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH16 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : (0 <= len)) (PreH22 : (len < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ”
).

Definition concatenate_partial_solve_wit_4_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= i)) (PreH12 : (i < strings_size_pre)) (PreH13 : (out <> 0)) (PreH14 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH16 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : (0 <= len)) (PreH22 : (len < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ”
.

Definition concatenate_partial_solve_wit_4_pure_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (k <= INT_MAX)) (PreH3 : (len <= INT_MAX)) (PreH4 : (strings_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (total >= INT_MIN)) (PreH7 : (k >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (strings_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= i)) (PreH12 : (i < strings_size_pre)) (PreH13 : (out <> 0)) (PreH14 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH15 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH16 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH17 : (rows_well_formed_28 rows strings_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH19 : (problem_28_pre_z rows )) (PreH20 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH21 : (0 <= len)) (PreH22 : (len < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ”
.

Definition concatenate_partial_solve_wit_4_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (len: Z) (k: Z) (total: Z) (cur: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))))) (PreH5 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )) (PreH11 : (0 <= len)) (PreH12 : (len < INT_MAX)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.undef_seg out (k + len ) total )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (len = (string_length ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z)))))))) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (all_ascii (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ”
  &&  (CharArray.undef_full (out + (k * sizeof(CHAR) ) ) len )
  **  (CharArray.full cur len (row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out (k + len ) total )
.

Definition concatenate_partial_solve_wit_4 := concatenate_partial_solve_wit_4_pure -> concatenate_partial_solve_wit_4_aux.

Definition concatenate_partial_solve_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (k: Z) (total: Z) (PreH1 : (out <> 0)) (PreH2 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH3 : (total = (1 + k ))) (PreH4 : (k < total)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ (total = (1 + k )) ” 
  &&  “ (k < total) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.seg out 0 k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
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
