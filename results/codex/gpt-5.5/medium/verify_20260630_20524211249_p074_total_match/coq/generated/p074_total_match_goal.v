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
Require Import p074_total_match.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function total_match -----*)

Definition total_match_safety_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "num1" ) )) # Int  |->_)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "num2" ) )) # Int  |->_)
  **  ((( &( "num1" ) )) # Int  |-> 0)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_3 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "num2" ) )) # Int  |-> 0)
  **  ((( &( "num1" ) )) # Int  |-> 0)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_4 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "num2" ) )) # Int  |-> 0)
  **  ((( &( "num1" ) )) # Int  |-> 0)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_5 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "num2" ) )) # Int  |-> 0)
  **  ((( &( "num1" ) )) # Int  |-> 0)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_6 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH4 : (num2 = 0)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (total_prefix_state_74 rows1 i num1 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num1 + len )) ”
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH4 : (num2 = 0)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (total_prefix_state_74 rows1 i num1 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num1 + len )) ”
).

Definition total_match_safety_wit_6_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH4 : (num2 = 0)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (total_prefix_state_74 rows1 i num1 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ”
.

Definition total_match_safety_wit_6_split_goal_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH4 : (num2 = 0)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (total_prefix_state_74 rows1 i num1 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((INT_MIN) <= (num1 + len )) ”
.

Definition total_match_safety_wit_7 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 (i + 1 ) num1 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition total_match_safety_wit_8 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (cur0: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_9 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH4 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num2 + len )) ”
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH4 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num2 + len )) ”
).

Definition total_match_safety_wit_9_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH4 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ”
.

Definition total_match_safety_wit_9_split_goal_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH4 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (num2 + len )) ”
.

Definition total_match_safety_wit_10 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH7 : (total_prefix_state_74 rows2 (i + 1 ) num2 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition total_match_entail_wit_1 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= lst1_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (total_prefix_state_74 rows1 0 0 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows1 0 0 ) ”
  &&  emp
).

Definition total_match_entail_wit_1_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows1 0 0 ) ”
.

Definition total_match_entail_wit_2 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (i: Z) (PreH1 : (i < lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ”
  &&  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
).

Definition total_match_entail_wit_2_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
.

Definition total_match_entail_wit_3 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (len0: Z) (i: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ”
  &&  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
  &&  emp
).

Definition total_match_entail_wit_3_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ”
.

Definition total_match_entail_wit_3_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
.

Definition total_match_entail_wit_4 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (len0: Z) (i: Z) (num2: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX)) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ”
  &&  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num2: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX)) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ”
  &&  emp
).

Definition total_match_entail_wit_4_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num2: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH11 : ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX)) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ”
.

Definition total_match_entail_wit_5 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH4 : (num2 = 0)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH5 : (num2 = 0)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
).

Definition total_match_entail_wit_5_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH5 : (num2 = 0)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ”
.

Definition total_match_entail_wit_5_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH5 : (num2 = 0)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (len < INT_MAX) ”
.

Definition total_match_entail_wit_5_split_goal_3 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH5 : (num2 = 0)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= len) ”
.

Definition total_match_entail_wit_5_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH5 : (num2 = 0)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
.

Definition total_match_entail_wit_6 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (len: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 (i + 1 ) num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst1_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (total_prefix_state_74 rows1 (i + 1 ) num1 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Definition total_match_entail_wit_7 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= lst2_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 0 num2 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 0 num2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (0 <= lst2_size_pre) ”
  &&  emp
).

Definition total_match_entail_wit_7_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 0 num2 ) ”
.

Definition total_match_entail_wit_7_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ”
.

Definition total_match_entail_wit_7_split_goal_3 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len0: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (0 <= lst2_size_pre) ”
.

Definition total_match_entail_wit_8 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num2: Z) (num1: Z) (len0: Z) (i: Z) (PreH1 : (i < lst2_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num2: Z) (num1: Z) (len0: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH8 : (total_prefix_state_74 rows2 i num2 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
).

Definition total_match_entail_wit_8_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num2: Z) (num1: Z) (len0: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH8 : (total_prefix_state_74 rows2 i num2 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
.

Definition total_match_entail_wit_9 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (len0: Z) (i: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
  &&  emp
).

Definition total_match_entail_wit_9_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  TT && emp 
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
.

Definition total_match_entail_wit_9_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  TT && emp 
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
.

Definition total_match_entail_wit_10 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (len0: Z) (i: Z) (num1: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH8 : (total_prefix_state_74 rows2 i num2 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num1: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH8 : (total_prefix_state_74 rows2 i num2 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ”
  &&  emp
).

Definition total_match_entail_wit_10_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len0: Z) (i: Z) (num1: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size_pre)) (PreH5 : (0 <= len0)) (PreH6 : (len0 < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH8 : (total_prefix_state_74 rows2 i num2 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH12 : ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ”
.

Definition total_match_entail_wit_11 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH4 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH5 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len) ”
  &&  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
).

Definition total_match_entail_wit_11_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH5 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ”
.

Definition total_match_entail_wit_11_split_goal_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH5 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (len < INT_MAX) ”
.

Definition total_match_entail_wit_11_split_goal_3 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH5 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= len) ”
.

Definition total_match_entail_wit_11_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH5 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Definition total_match_entail_wit_12 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (len: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH7 : (total_prefix_state_74 rows2 (i + 1 ) num2 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst2_size_pre) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 (i + 1 ) num2 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Definition total_match_return_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num2: Z) (num1: Z) (len0: Z) (i: Z) (retval: Z) (PreH1 : (num1 <= num2)) (PreH2 : (retval <> 0)) (PreH3 : (i >= lst2_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst2_size_pre)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH9 : (total_prefix_state_74 rows2 i num2 )) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> lst1_pre)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst1_size_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  (EX (data: Z)  (output_rows: (@list (@list Z)))  (output_size: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 100) ” 
  &&  “ (problem_74_spec_z rows1 rows2 output_rows ) ” 
  &&  “ (data = lst1_pre) ” 
  &&  “ (output_size = lst1_size_pre) ” 
  &&  “ (output_rows = rows1) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 ))
  ||
  (EX (data: Z)  (output_rows: (@list (@list Z)))  (output_size: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 100) ” 
  &&  “ (problem_74_spec_z rows1 rows2 output_rows ) ” 
  &&  “ (data = lst2_pre) ” 
  &&  “ (output_size = lst2_size_pre) ” 
  &&  “ (output_rows = rows2) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 ))
.

Definition total_match_return_wit_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num2: Z) (num1: Z) (len0: Z) (i: Z) (retval: Z) (PreH1 : (num1 > num2)) (PreH2 : (retval <> 0)) (PreH3 : (i >= lst2_size_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst2_size_pre)) (PreH6 : (0 <= len0)) (PreH7 : (len0 < INT_MAX)) (PreH8 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH9 : (total_prefix_state_74 rows2 i num2 )) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> lst2_pre)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst2_size_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  (EX (data: Z)  (output_rows: (@list (@list Z)))  (output_size: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 100) ” 
  &&  “ (problem_74_spec_z rows1 rows2 output_rows ) ” 
  &&  “ (data = lst1_pre) ” 
  &&  “ (output_size = lst1_size_pre) ” 
  &&  “ (output_rows = rows1) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 ))
  ||
  (EX (data: Z)  (output_rows: (@list (@list Z)))  (output_size: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= 100) ” 
  &&  “ (problem_74_spec_z rows1 rows2 output_rows ) ” 
  &&  “ (data = lst2_pre) ” 
  &&  “ (output_size = lst2_size_pre) ” 
  &&  “ (output_rows = rows2) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 ))
.

Definition total_match_partial_solve_wit_1_pure := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (len0: Z) (i: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX)) (PreH10 : (total_prefix_state_74 rows1 i num1 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ”
.

Definition total_match_partial_solve_wit_1_aux := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (len0: Z) (i: Z) (num2: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH9 : ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX)) (PreH10 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ”
  &&  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Definition total_match_partial_solve_wit_1 := total_match_partial_solve_wit_1_pure -> total_match_partial_solve_wit_1_aux.

Definition total_match_partial_solve_wit_2_pure := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (len0: Z) (i: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len0)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
.

Definition total_match_partial_solve_wit_2_aux := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (len0: Z) (i: Z) (num1: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= len0)) (PreH4 : (len0 < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH10 : ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX)) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition total_match_partial_solve_wit_2 := total_match_partial_solve_wit_2_pure -> total_match_partial_solve_wit_2_aux.

Definition total_match_partial_solve_wit_3 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num2: Z) (num1: Z) (len0: Z) (i: Z) (PreH1 : (i >= lst2_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size_pre)) (PreH4 : (0 <= len0)) (PreH5 : (len0 < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (i >= lst2_size_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst2_size_pre) ” 
  &&  “ (0 <= len0) ” 
  &&  “ (len0 < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_total_match_safety_wit_1 : total_match_safety_wit_1.
Axiom proof_of_total_match_safety_wit_2 : total_match_safety_wit_2.
Axiom proof_of_total_match_safety_wit_3 : total_match_safety_wit_3.
Axiom proof_of_total_match_safety_wit_4 : total_match_safety_wit_4.
Axiom proof_of_total_match_safety_wit_5 : total_match_safety_wit_5.
Axiom proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Axiom proof_of_total_match_safety_wit_7 : total_match_safety_wit_7.
Axiom proof_of_total_match_safety_wit_8 : total_match_safety_wit_8.
Axiom proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Axiom proof_of_total_match_safety_wit_10 : total_match_safety_wit_10.
Axiom proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Axiom proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Axiom proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Axiom proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Axiom proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Axiom proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Axiom proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Axiom proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Axiom proof_of_total_match_entail_wit_9 : total_match_entail_wit_9.
Axiom proof_of_total_match_entail_wit_10 : total_match_entail_wit_10.
Axiom proof_of_total_match_entail_wit_11 : total_match_entail_wit_11.
Axiom proof_of_total_match_entail_wit_12 : total_match_entail_wit_12.
Axiom proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Axiom proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Axiom proof_of_total_match_partial_solve_wit_1_pure : total_match_partial_solve_wit_1_pure.
Axiom proof_of_total_match_partial_solve_wit_1 : total_match_partial_solve_wit_1.
Axiom proof_of_total_match_partial_solve_wit_2_pure : total_match_partial_solve_wit_2_pure.
Axiom proof_of_total_match_partial_solve_wit_2 : total_match_partial_solve_wit_2.
Axiom proof_of_total_match_partial_solve_wit_3 : total_match_partial_solve_wit_3.

End VC_Correct.
