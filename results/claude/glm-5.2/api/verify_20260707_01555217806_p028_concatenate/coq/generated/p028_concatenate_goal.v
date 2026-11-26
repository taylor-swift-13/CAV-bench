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
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH9 : (0 <= (total + len0 ))) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH9 : (0 <= (total + len0 ))) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + len0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + len0 )) ”
).

Definition concatenate_safety_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH9 : (0 <= (total + len0 ))) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((total + len0 ) <= INT_MAX) ”
.

Definition concatenate_safety_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH9 : (0 <= (total + len0 ))) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (total + len0 )) ”
.

Definition concatenate_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH9 : (0 <= (total + len0 ))) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> (total + len0 ))
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (cur: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (k = 0)) (PreH11 : (len = 0)) (PreH12 : (len0 >= 0)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.undef_full out total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition concatenate_safety_wit_11 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH13 : (0 <= (k + len ))) (PreH14 : ((k + len ) <= total)) (PreH15 : (len0 >= 0)) (PreH16 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app ((concat_prefix_payload_28 (rows) (i))) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((k + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + len )) ”
.

Definition concatenate_safety_wit_12 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH13 : (0 <= (k + len ))) (PreH14 : ((k + len ) <= total)) (PreH15 : (len0 >= 0)) (PreH16 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> (k + len ))
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app ((concat_prefix_payload_28 (rows) (i))) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition concatenate_safety_wit_13 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (cur: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : (problem_28_pre_z rows )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH10 : ((k + 1 ) = total)) (PreH11 : (0 <= k)) (PreH12 : (len0 >= 0)) (PreH13 : (len >= 0)) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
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
  &&  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 >= 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ”
  &&  emp
).

Definition concatenate_entail_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) ,
  TT && emp 
|--
  “ (1 = (1 + (concat_prefix_len_28 (rows) (0)) )) ”
.

Definition concatenate_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ” 
  &&  “ (0 <= total) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH11 : (0 <= total)) (PreH12 : (out = 0)) (PreH13 : (k = 0)) (PreH14 : (len = 0)) (PreH15 : (len0 >= 0)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH11 : (0 <= total)) (PreH12 : (out = 0)) (PreH13 : (k = 0)) (PreH14 : (len = 0)) (PreH15 : (len0 >= 0)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (0 <= total)) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 >= 0)) ,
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
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ” 
  &&  “ (0 <= total) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_4 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (0 <= (total + retval )) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  TT && emp 
|--
  “ (0 <= (total + retval )) ” 
  &&  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ”
  &&  emp
).

Definition concatenate_entail_wit_4_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  TT && emp 
|--
  “ (0 <= (total + retval )) ”
.

Definition concatenate_entail_wit_4_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  TT && emp 
|--
  “ ((total + retval ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ”
.

Definition concatenate_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH9 : (0 <= (total + len0 ))) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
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
  &&  “ ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) )) ” 
  &&  “ (0 <= (total + len0 )) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH10 : (0 <= (total + len0 ))) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (len0 >= 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_5_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH10 : (0 <= (total + len0 ))) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (len0 >= 0) ”
.

Definition concatenate_entail_wit_5_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (len0: Z) (out: Z) (k: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : ((total + len0 ) = (1 + (concat_prefix_len_28 (rows) ((i + 1 ))) ))) (PreH10 : (0 <= (total + len0 ))) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_6 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  TT && emp 
|--
  “ (total < INT_MAX) ” 
  &&  “ (0 < total) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ”
  &&  emp
).

Definition concatenate_entail_wit_6_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  TT && emp 
|--
  “ (total < INT_MAX) ”
.

Definition concatenate_entail_wit_6_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  TT && emp 
|--
  “ (0 < total) ”
.

Definition concatenate_entail_wit_6_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len0: Z) (len: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH10 : (0 <= total)) (PreH11 : (out = 0)) (PreH12 : (k = 0)) (PreH13 : (len = 0)) (PreH14 : (len0 >= 0)) ,
  TT && emp 
|--
  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ”
.

Definition concatenate_entail_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH6 : (problem_28_pre_z rows )) (PreH7 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH8 : (0 < total)) (PreH9 : (total < INT_MAX)) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 >= 0)) ,
  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharArray.undef_full retval total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_8 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (k = 0)) (PreH11 : (len = 0)) (PreH12 : (len0 >= 0)) ,
  (CharArray.undef_full out total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (0))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= total) ” 
  &&  “ (len0 >= 0) ” 
  &&  “ (len >= 0) ”
  &&  (CharArray.full out k (concat_prefix_payload_28 (rows) (0)) )
  **  (CharArray.undef_seg out k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (k = 0)) (PreH11 : (len = 0)) (PreH12 : (len0 >= 0)) ,
  (CharArray.undef_full out total )
|--
  “ (k = (concat_prefix_len_28 (rows) (0))) ” 
  &&  “ ((concat_prefix_payload_28 (rows) (0)) = (@nil Z)) ”
  &&  (CharArray.undef_full out total )
).

Definition concatenate_entail_wit_8_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (k = 0)) (PreH11 : (len = 0)) (PreH12 : (len0 >= 0)) ,
  (CharArray.undef_full out total )
|--
  “ (k = (concat_prefix_len_28 (rows) (0))) ”
.

Definition concatenate_entail_wit_8_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (k = 0)) (PreH11 : (len = 0)) (PreH12 : (len0 >= 0)) ,
  (CharArray.undef_full out total )
|--
  “ ((concat_prefix_payload_28 (rows) (0)) = (@nil Z)) ”
.

Definition concatenate_entail_wit_8_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (k = 0)) (PreH11 : (len = 0)) (PreH12 : (len0 >= 0)) ,
  (CharArray.undef_full out total )
|--
  (CharArray.undef_full out total )
.

Definition concatenate_entail_wit_9 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len >= 0)) ,
  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (len0 >= 0) ” 
  &&  “ (len >= 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH15 : (0 <= k)) (PreH16 : (k <= total)) (PreH17 : (len0 >= 0)) (PreH18 : (len >= 0)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition concatenate_entail_wit_9_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (0 <= strings_size_pre)) (PreH6 : (strings_size_pre <= 100)) (PreH7 : (rows_well_formed_28 rows strings_size_pre )) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH9 : (problem_28_pre_z rows )) (PreH10 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH11 : (0 < total)) (PreH12 : (total < INT_MAX)) (PreH13 : (out <> 0)) (PreH14 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH15 : (0 <= k)) (PreH16 : (k <= total)) (PreH17 : (len0 >= 0)) (PreH18 : (len >= 0)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition concatenate_entail_wit_10 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (len0 >= 0)) (PreH15 : (len >= 0)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (len0 >= 0) ” 
  &&  “ (len >= 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_entail_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (retval: Z) (PreH1 : (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (len0 >= 0)) (PreH16 : (len >= 0)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ ((k + retval ) <= total) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (retval: Z) (PreH1 : (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (len0 >= 0)) (PreH16 : (len >= 0)) ,
  TT && emp 
|--
  “ ((k + retval ) <= total) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition concatenate_entail_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (retval: Z) (PreH1 : (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (len0 >= 0)) (PreH16 : (len >= 0)) ,
  TT && emp 
|--
  “ ((k + retval ) <= total) ”
.

Definition concatenate_entail_wit_11_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (retval: Z) (PreH1 : (retval = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (len0 >= 0)) (PreH16 : (len >= 0)) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition concatenate_entail_wit_12 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= len)) (PreH16 : ((k + len ) <= total)) (PreH17 : (len0 >= 0)) ,
  (CharArray.full out (k + len ) (app ((concat_prefix_payload_28 (rows) (i))) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out (k + len ) total )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) <= total) ” 
  &&  “ (len0 >= 0) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app ((concat_prefix_payload_28 (rows) (i))) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out (k + len ) total )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= len)) (PreH16 : ((k + len ) <= total)) (PreH17 : (len0 >= 0)) ,
  TT && emp 
|--
  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ”
  &&  emp
).

Definition concatenate_entail_wit_12_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= len)) (PreH16 : ((k + len ) <= total)) (PreH17 : (len0 >= 0)) ,
  TT && emp 
|--
  “ (0 <= (k + len )) ”
.

Definition concatenate_entail_wit_12_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (retval: Z) (PreH1 : (retval = (out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH15 : (0 <= len)) (PreH16 : ((k + len ) <= total)) (PreH17 : (len0 >= 0)) ,
  TT && emp 
|--
  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ”
.

Definition concatenate_entail_wit_13 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH13 : (0 <= (k + len ))) (PreH14 : ((k + len ) <= total)) (PreH15 : (len0 >= 0)) (PreH16 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out (k + len ) (app ((concat_prefix_payload_28 (rows) (i))) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) )
  **  (CharArray.undef_seg out (k + len ) total )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 )))) ” 
  &&  “ (0 <= (k + len )) ” 
  &&  “ ((k + len ) <= total) ” 
  &&  “ (len0 >= 0) ” 
  &&  “ (len >= 0) ”
  &&  (CharArray.full out (k + len ) (concat_prefix_payload_28 (rows) ((i + 1 ))) )
  **  (CharArray.undef_seg out (k + len ) total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH14 : (0 <= (k + len ))) (PreH15 : ((k + len ) <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (len >= 0) ” 
  &&  “ ((app ((concat_prefix_payload_28 (rows) (i))) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (concat_prefix_payload_28 (rows) ((i + 1 )))) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition concatenate_entail_wit_13_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH14 : (0 <= (k + len ))) (PreH15 : ((k + len ) <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (len >= 0) ”
.

Definition concatenate_entail_wit_13_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH14 : (0 <= (k + len ))) (PreH15 : ((k + len ) <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ ((app ((concat_prefix_payload_28 (rows) (i))) ((row_payload_z_28 ((Znth (i) (rows) ((@nil Z))))))) = (concat_prefix_payload_28 (rows) ((i + 1 )))) ”
.

Definition concatenate_entail_wit_13_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p_2)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : ((k + len ) = (concat_prefix_len_28 (rows) ((i + 1 ))))) (PreH14 : (0 <= (k + len ))) (PreH15 : ((k + len ) <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_entail_wit_14 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len >= 0)) ,
  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ ((k + 1 ) = total) ” 
  &&  “ (0 <= k) ” 
  &&  “ (len0 >= 0) ” 
  &&  “ (len >= 0) ”
  &&  (CharArray.full out k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len >= 0)) ,
  TT && emp 
|--
  “ ((k + 1 ) = total) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ ((concat_prefix_payload_28 (rows) (i)) = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
  &&  emp
).

Definition concatenate_entail_wit_14_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len >= 0)) ,
  TT && emp 
|--
  “ ((k + 1 ) = total) ”
.

Definition concatenate_entail_wit_14_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len >= 0)) ,
  TT && emp 
|--
  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ”
.

Definition concatenate_entail_wit_14_split_goal_3 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (len: Z) (len0: Z) (k: Z) (out: Z) (total: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (0 <= strings_size_pre)) (PreH5 : (strings_size_pre <= 100)) (PreH6 : (rows_well_formed_28 rows strings_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH8 : (problem_28_pre_z rows )) (PreH9 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH10 : (0 < total)) (PreH11 : (total < INT_MAX)) (PreH12 : (out <> 0)) (PreH13 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH14 : (0 <= k)) (PreH15 : (k <= total)) (PreH16 : (len0 >= 0)) (PreH17 : (len >= 0)) ,
  TT && emp 
|--
  “ ((concat_prefix_payload_28 (rows) (i)) = (concat_prefix_payload_28 (rows) (strings_size_pre))) ”
.

Definition concatenate_return_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : (problem_28_pre_z rows )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH10 : ((k + 1 ) = total)) (PreH11 : (0 <= k)) (PreH12 : (len0 >= 0)) (PreH13 : (len >= 0)) ,
  (CharArray.full out (k + 1 ) (app ((concat_prefix_payload_28 (rows) (strings_size_pre))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (k + 1 ) total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_28 rows strings_size_pre )) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH11 : ((k + 1 ) = total)) (PreH12 : (0 <= k)) (PreH13 : (len0 >= 0)) (PreH14 : (len >= 0)) ,
  (CharArray.full out (k + 1 ) (app ((concat_prefix_payload_28 (rows) (strings_size_pre))) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (problem_28_spec_z rows out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition concatenate_partial_solve_wit_1_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (0 <= total)) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 >= 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (len0 >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH22 : (0 <= total)) (PreH23 : (out = 0)) (PreH24 : (k = 0)) (PreH25 : (len = 0)) (PreH26 : (len0 >= 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
).

Definition concatenate_partial_solve_wit_1_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (len0 <= INT_MAX)) (PreH2 : (len <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (len0 >= INT_MIN)) (PreH8 : (len >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH22 : (0 <= total)) (PreH23 : (out = 0)) (PreH24 : (k = 0)) (PreH25 : (len = 0)) (PreH26 : (len0 >= 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (i)) ))) (PreH9 : (0 <= total)) (PreH10 : (out = 0)) (PreH11 : (k = 0)) (PreH12 : (len = 0)) (PreH13 : (len0 >= 0)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (i)) )) ” 
  &&  “ (0 <= total) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_1 := concatenate_partial_solve_wit_1_pure -> concatenate_partial_solve_wit_1_aux.

Definition concatenate_partial_solve_wit_2_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (cur: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out = 0)) (PreH10 : (k = 0)) (PreH11 : (len = 0)) (PreH12 : (len0 >= 0)) ,
  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH5 : (problem_28_pre_z rows )) (PreH6 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH7 : (0 < total)) (PreH8 : (total < INT_MAX)) (PreH9 : (out = 0)) (PreH10 : (k = 0)) (PreH11 : (len = 0)) (PreH12 : (len0 >= 0)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (total > 0) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (len = 0) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition concatenate_partial_solve_wit_2 := concatenate_partial_solve_wit_2_pure -> concatenate_partial_solve_wit_2_aux.

Definition concatenate_partial_solve_wit_3_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (len0 >= 0)) (PreH15 : (len >= 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len0 <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (len >= INT_MIN)) (PreH8 : (len0 >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH22 : (0 < total)) (PreH23 : (total < INT_MAX)) (PreH24 : (out <> 0)) (PreH25 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH26 : (0 <= k)) (PreH27 : (len0 >= 0)) (PreH28 : (len >= 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
).

Definition concatenate_partial_solve_wit_3_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (len0 <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (strings_size_pre <= INT_MAX)) (PreH6 : (i <= INT_MAX)) (PreH7 : (len >= INT_MIN)) (PreH8 : (len0 >= INT_MIN)) (PreH9 : (k >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (strings_size_pre >= INT_MIN)) (PreH12 : (i >= INT_MIN)) (PreH13 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= i)) (PreH15 : (i < strings_size_pre)) (PreH16 : (0 <= strings_size_pre)) (PreH17 : (strings_size_pre <= 100)) (PreH18 : (rows_well_formed_28 rows strings_size_pre )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH20 : (problem_28_pre_z rows )) (PreH21 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH22 : (0 < total)) (PreH23 : (total < INT_MAX)) (PreH24 : (out <> 0)) (PreH25 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH26 : (0 <= k)) (PreH27 : (len0 >= 0)) (PreH28 : (len >= 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition concatenate_partial_solve_wit_3_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (0 <= k)) (PreH14 : (len0 >= 0)) (PreH15 : (len >= 0)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (0 <= k) ” 
  &&  “ (len0 >= 0) ” 
  &&  “ (len >= 0) ”
  &&  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
.

Definition concatenate_partial_solve_wit_3 := concatenate_partial_solve_wit_3_pure -> concatenate_partial_solve_wit_3_aux.

Definition concatenate_partial_solve_wit_4_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= len)) (PreH15 : ((k + len ) <= total)) (PreH16 : (len0 >= 0)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "len0" ) )) # Int  |-> len0)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= len) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((out + (k * sizeof(CHAR) ) ) = (out + k )) ” 
  &&  “ ((k + len ) <= total) ” 
  &&  “ (0 <= k) ” 
  &&  “ (len < INT_MAX) ”
.

Definition concatenate_partial_solve_wit_4_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (total: Z) (out: Z) (k: Z) (len: Z) (len0: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= strings_size_pre)) (PreH4 : (strings_size_pre <= 100)) (PreH5 : (rows_well_formed_28 rows strings_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX))) (PreH7 : (problem_28_pre_z rows )) (PreH8 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH9 : (0 < total)) (PreH10 : (total < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (k = (concat_prefix_len_28 (rows) (i)))) (PreH13 : (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z))))))) (PreH14 : (0 <= len)) (PreH15 : ((k + len ) <= total)) (PreH16 : (len0 >= 0)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
|--
  “ (0 <= len) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ ((out + (k * sizeof(CHAR) ) ) = (out + k )) ” 
  &&  “ ((k + len ) <= total) ” 
  &&  “ (0 <= k) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p <= strings_size_pre)) -> (((concat_prefix_len_28 (rows) (p)) + 1 ) < INT_MAX)) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (i))) ” 
  &&  “ (len = (row_len_z_28 ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((k + len ) <= total) ” 
  &&  “ (len0 >= 0) ”
  &&  (CharArray.full out k (concat_prefix_payload_28 (rows) (i)) )
  **  (CharArray.undef_seg out k total )
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition concatenate_partial_solve_wit_4 := concatenate_partial_solve_wit_4_pure -> concatenate_partial_solve_wit_4_aux.

Definition concatenate_partial_solve_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (total: Z) (out: Z) (k: Z) (len0: Z) (len: Z) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_28 rows strings_size_pre )) (PreH4 : (problem_28_pre_z rows )) (PreH5 : (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) ))) (PreH6 : (0 < total)) (PreH7 : (total < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (k = (concat_prefix_len_28 (rows) (strings_size_pre)))) (PreH10 : ((k + 1 ) = total)) (PreH11 : (0 <= k)) (PreH12 : (len0 >= 0)) (PreH13 : (len >= 0)) ,
  (CharArray.full out k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharArray.undef_seg out k total )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= strings_size_pre) ” 
  &&  “ (strings_size_pre <= 100) ” 
  &&  “ (rows_well_formed_28 rows strings_size_pre ) ” 
  &&  “ (problem_28_pre_z rows ) ” 
  &&  “ (total = (1 + (concat_prefix_len_28 (rows) (strings_size_pre)) )) ” 
  &&  “ (0 < total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (k = (concat_prefix_len_28 (rows) (strings_size_pre))) ” 
  &&  “ ((k + 1 ) = total) ” 
  &&  “ (0 <= k) ” 
  &&  “ (len0 >= 0) ” 
  &&  “ (len >= 0) ”
  &&  (((out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out k k total )
  **  (CharArray.full out k (concat_prefix_payload_28 (rows) (strings_size_pre)) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.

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
