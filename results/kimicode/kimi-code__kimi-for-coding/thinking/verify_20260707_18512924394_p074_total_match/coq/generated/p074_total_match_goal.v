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
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num1 + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num1 + retval )) ”
) \/
(
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num1 + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num1 + retval )) ”
).

Definition total_match_safety_wit_6_split_goal_1 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num1 + retval ) <= INT_MAX) ”
.

Definition total_match_safety_wit_6_split_goal_2 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (num1 + retval )) ”
.

Definition total_match_safety_wit_7 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num1" ) )) # Int  |-> (num1 + retval ))
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition total_match_safety_wit_8 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (cur_ptr: Z) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (PreH1 : (i >= lst1_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size)) (PreH4 : (0 <= lst1_size)) (PreH5 : (lst1_size <= 100)) (PreH6 : (0 <= len)) (PreH7 : (len <= INT_MAX)) (PreH8 : (0 <= num1)) (PreH9 : (num1 <= INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size )) (PreH11 : (total_prefix_state_74 rows1 i num1 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_ptr)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_9 := 
(
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size)) (PreH5 : (0 <= lst2_size)) (PreH6 : (lst2_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num2)) (PreH10 : (num2 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows2 lst2_size )) (PreH12 : (total_prefix_state_74 rows2 i num2 )) (PreH13 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num2 + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num2 + retval )) ”
) \/
(
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size)) (PreH5 : (0 <= lst2_size)) (PreH6 : (lst2_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num2)) (PreH10 : (num2 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows2 lst2_size )) (PreH12 : (total_prefix_state_74 rows2 i num2 )) (PreH13 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num2 + retval ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num2 + retval )) ”
).

Definition total_match_safety_wit_9_split_goal_1 := 
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size)) (PreH5 : (0 <= lst2_size)) (PreH6 : (lst2_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num2)) (PreH10 : (num2 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows2 lst2_size )) (PreH12 : (total_prefix_state_74 rows2 i num2 )) (PreH13 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num2 + retval ) <= INT_MAX) ”
.

Definition total_match_safety_wit_9_split_goal_2 := 
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size)) (PreH5 : (0 <= lst2_size)) (PreH6 : (lst2_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num2)) (PreH10 : (num2 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows2 lst2_size )) (PreH12 : (total_prefix_state_74 rows2 i num2 )) (PreH13 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (num2 + retval )) ”
.

Definition total_match_safety_wit_10 := 
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size)) (PreH5 : (0 <= lst2_size)) (PreH6 : (lst2_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num2)) (PreH10 : (num2 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows2 lst2_size )) (PreH12 : (total_prefix_state_74 rows2 i num2 )) (PreH13 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "num2" ) )) # Int  |-> (num2 + retval ))
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition total_match_entail_wit_1 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (0 <= lst1_size_pre)) (PreH2 : (lst1_size_pre <= 100)) (PreH3 : (0 <= lst2_size_pre)) (PreH4 : (lst2_size_pre <= 100)) (PreH5 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH6 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "num2" ) )) # Int  |-> 0)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= lst1_size_pre) ” 
  &&  “ (0 <= lst1_size_pre) ” 
  &&  “ (lst1_size_pre <= 100) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (total_prefix_state_74 rows1 0 0 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (lst2_size_pre <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (lst2_size_pre >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (0 <= lst1_size_pre)) (PreH6 : (lst1_size_pre <= 100)) (PreH7 : (0 <= lst2_size_pre)) (PreH8 : (lst2_size_pre <= 100)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "num2" ) )) # Int  |-> 0)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (total_prefix_state_74 rows1 0 0 ) ”
  &&  emp
).

Definition total_match_entail_wit_1_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (PreH1 : (lst2_size_pre <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (lst2_size_pre >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (0 <= lst1_size_pre)) (PreH6 : (lst1_size_pre <= 100)) (PreH7 : (0 <= lst2_size_pre)) (PreH8 : (lst2_size_pre <= 100)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "num2" ) )) # Int  |-> 0)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (total_prefix_state_74 rows1 0 0 ) ”
.

Definition total_match_entail_wit_2 := 
(
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= lst1_size) ” 
  &&  “ (lst1_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
  &&  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
) \/
(
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr_2 rows1 )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
).

Definition total_match_entail_wit_2_split_goal_1 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr_2 rows1 )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
.

Definition total_match_entail_wit_2_split_goal_2 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr_2 rows1 )
|--
  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ”
.

Definition total_match_entail_wit_2_split_goal_3 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr_2 rows1 )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition total_match_entail_wit_2_split_goal_spatial := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr_2 rows1 )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
.

Definition total_match_entail_wit_3 := 
(
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst1_size) ” 
  &&  “ (0 <= lst1_size) ” 
  &&  “ (lst1_size <= 100) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= (num1 + retval )) ” 
  &&  “ ((num1 + retval ) <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + retval ) ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size rows1 )
) \/
(
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + retval ) ) ” 
  &&  “ ((num1 + retval ) <= INT_MAX) ” 
  &&  “ (0 <= (num1 + retval )) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= retval) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size rows1 )
).

Definition total_match_entail_wit_3_split_goal_1 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + retval ) ) ”
.

Definition total_match_entail_wit_3_split_goal_2 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num1 + retval ) <= INT_MAX) ”
.

Definition total_match_entail_wit_3_split_goal_3 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= (num1 + retval )) ”
.

Definition total_match_entail_wit_3_split_goal_4 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (retval <= INT_MAX) ”
.

Definition total_match_entail_wit_3_split_goal_5 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= retval) ”
.

Definition total_match_entail_wit_3_split_goal_spatial := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size)) (PreH5 : (0 <= lst1_size)) (PreH6 : (lst1_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full lst1_pre lst1_size rows1 )
.

Definition total_match_entail_wit_4 := 
(
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (PreH1 : (i >= lst1_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size)) (PreH4 : (0 <= lst1_size)) (PreH5 : (lst1_size <= 100)) (PreH6 : (0 <= len)) (PreH7 : (len <= INT_MAX)) (PreH8 : (0 <= num1)) (PreH9 : (num1 <= INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size )) (PreH11 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  EX (num2: Z)  (lst2_size: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (lst2_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num1 = (rows_total_len_z_74 (rows1))) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (total_prefix_state_74 rows2 0 num2 ) ”
  &&  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
) \/
(
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z) (PreH1 : (i >= lst1_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size)) (PreH4 : (0 <= lst1_size)) (PreH5 : (lst1_size <= 100)) (PreH6 : (0 <= len)) (PreH7 : (len <= INT_MAX)) (PreH8 : (0 <= num1)) (PreH9 : (num1 <= INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size )) (PreH11 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  EX (num2: Z)  (lst2_size: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (lst2_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num1 = (rows_total_len_z_74 (rows1))) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (total_prefix_state_74 rows2 0 num2 ) ”
  &&  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
).

Definition total_match_entail_wit_5 := 
(
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size)) (PreH5 : (0 <= lst2_size)) (PreH6 : (lst2_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num1)) (PreH10 : (num1 <= INT_MAX)) (PreH11 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH12 : (0 <= num2)) (PreH13 : (num2 <= INT_MAX)) (PreH14 : (rows_well_formed_74 rows1 lst1_size )) (PreH15 : (rows_well_formed_74 rows2 lst2_size )) (PreH16 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharPtrArray2.full lst2_pre lst2_size rows2 )
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (lst2_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
  &&  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
) \/
(
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (lst1_size <= INT_MAX)) (PreH2 : (lst1_size >= INT_MIN)) (PreH3 : (num1 >= INT_MIN)) (PreH4 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH5 : (i < lst2_size)) (PreH6 : (0 <= i)) (PreH7 : (i <= lst2_size)) (PreH8 : (0 <= lst2_size)) (PreH9 : (lst2_size <= 100)) (PreH10 : (0 <= len)) (PreH11 : (len <= INT_MAX)) (PreH12 : (0 <= num1)) (PreH13 : (num1 <= INT_MAX)) (PreH14 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH15 : (0 <= num2)) (PreH16 : (num2 <= INT_MAX)) (PreH17 : (rows_well_formed_74 rows1 lst1_size )) (PreH18 : (rows_well_formed_74 rows2 lst2_size )) (PreH19 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr_2 rows2 )
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
).

Definition total_match_entail_wit_5_split_goal_1 := 
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (lst1_size <= INT_MAX)) (PreH2 : (lst1_size >= INT_MIN)) (PreH3 : (num1 >= INT_MIN)) (PreH4 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH5 : (i < lst2_size)) (PreH6 : (0 <= i)) (PreH7 : (i <= lst2_size)) (PreH8 : (0 <= lst2_size)) (PreH9 : (lst2_size <= 100)) (PreH10 : (0 <= len)) (PreH11 : (len <= INT_MAX)) (PreH12 : (0 <= num1)) (PreH13 : (num1 <= INT_MAX)) (PreH14 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH15 : (0 <= num2)) (PreH16 : (num2 <= INT_MAX)) (PreH17 : (rows_well_formed_74 rows1 lst1_size )) (PreH18 : (rows_well_formed_74 rows2 lst2_size )) (PreH19 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr_2 rows2 )
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
.

Definition total_match_entail_wit_5_split_goal_2 := 
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (lst1_size <= INT_MAX)) (PreH2 : (lst1_size >= INT_MIN)) (PreH3 : (num1 >= INT_MIN)) (PreH4 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH5 : (i < lst2_size)) (PreH6 : (0 <= i)) (PreH7 : (i <= lst2_size)) (PreH8 : (0 <= lst2_size)) (PreH9 : (lst2_size <= 100)) (PreH10 : (0 <= len)) (PreH11 : (len <= INT_MAX)) (PreH12 : (0 <= num1)) (PreH13 : (num1 <= INT_MAX)) (PreH14 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH15 : (0 <= num2)) (PreH16 : (num2 <= INT_MAX)) (PreH17 : (rows_well_formed_74 rows1 lst1_size )) (PreH18 : (rows_well_formed_74 rows2 lst2_size )) (PreH19 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr_2 rows2 )
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ”
.

Definition total_match_entail_wit_5_split_goal_3 := 
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (lst1_size <= INT_MAX)) (PreH2 : (lst1_size >= INT_MIN)) (PreH3 : (num1 >= INT_MIN)) (PreH4 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH5 : (i < lst2_size)) (PreH6 : (0 <= i)) (PreH7 : (i <= lst2_size)) (PreH8 : (0 <= lst2_size)) (PreH9 : (lst2_size <= 100)) (PreH10 : (0 <= len)) (PreH11 : (len <= INT_MAX)) (PreH12 : (0 <= num1)) (PreH13 : (num1 <= INT_MAX)) (PreH14 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH15 : (0 <= num2)) (PreH16 : (num2 <= INT_MAX)) (PreH17 : (rows_well_formed_74 rows1 lst1_size )) (PreH18 : (rows_well_formed_74 rows2 lst2_size )) (PreH19 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr_2 rows2 )
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition total_match_entail_wit_5_split_goal_spatial := 
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (lst1_size <= INT_MAX)) (PreH2 : (lst1_size >= INT_MIN)) (PreH3 : (num1 >= INT_MIN)) (PreH4 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH5 : (i < lst2_size)) (PreH6 : (0 <= i)) (PreH7 : (i <= lst2_size)) (PreH8 : (0 <= lst2_size)) (PreH9 : (lst2_size <= 100)) (PreH10 : (0 <= len)) (PreH11 : (len <= INT_MAX)) (PreH12 : (0 <= num1)) (PreH13 : (num1 <= INT_MAX)) (PreH14 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH15 : (0 <= num2)) (PreH16 : (num2 <= INT_MAX)) (PreH17 : (rows_well_formed_74 rows1 lst1_size )) (PreH18 : (rows_well_formed_74 rows2 lst2_size )) (PreH19 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr_2 rows2 )
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
.

Definition total_match_entail_wit_6 := 
(
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size)) (PreH5 : (0 <= lst2_size)) (PreH6 : (lst2_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num2)) (PreH10 : (num2 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows2 lst2_size )) (PreH12 : (total_prefix_state_74 rows2 i num2 )) (PreH13 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (lst1_size: Z)  (num1: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst2_size) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (lst2_size <= 100) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num1 = (rows_total_len_z_74 (rows1))) ” 
  &&  “ (0 <= (num2 + retval )) ” 
  &&  “ ((num2 + retval ) <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + retval ) ) ”
  &&  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
) \/
(
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size)) (PreH5 : (0 <= lst2_size)) (PreH6 : (lst2_size <= 100)) (PreH7 : (0 <= len)) (PreH8 : (len <= INT_MAX)) (PreH9 : (0 <= num2)) (PreH10 : (num2 <= INT_MAX)) (PreH11 : (rows_well_formed_74 rows2 lst2_size )) (PreH12 : (total_prefix_state_74 rows2 i num2 )) (PreH13 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (lst1_size: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst2_size) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (lst2_size <= 100) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= INT_MAX) ” 
  &&  “ (0 <= (rows_total_len_z_74 (rows1))) ” 
  &&  “ ((rows_total_len_z_74 (rows1)) <= INT_MAX) ” 
  &&  “ (0 <= (num2 + retval )) ” 
  &&  “ ((num2 + retval ) <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + retval ) ) ”
  &&  ((( &( "num1" ) )) # Int  |-> (rows_total_len_z_74 (rows1)))
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
).

Definition total_match_return_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (retval: Z) (PreH1 : (num1 <= num2)) (PreH2 : (retval <> 0)) (PreH3 : (i >= lst2_size)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst2_size)) (PreH6 : (0 <= lst2_size)) (PreH7 : (lst2_size <= 100)) (PreH8 : (0 <= len)) (PreH9 : (len <= INT_MAX)) (PreH10 : (0 <= num1)) (PreH11 : (num1 <= INT_MAX)) (PreH12 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH13 : (0 <= num2)) (PreH14 : (num2 <= INT_MAX)) (PreH15 : (rows_well_formed_74 rows1 lst1_size )) (PreH16 : (rows_well_formed_74 rows2 lst2_size )) (PreH17 : (total_prefix_state_74 rows2 i num2 )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> lst1_pre)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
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
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (retval: Z) (PreH1 : (num1 > num2)) (PreH2 : (retval <> 0)) (PreH3 : (i >= lst2_size)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst2_size)) (PreH6 : (0 <= lst2_size)) (PreH7 : (lst2_size <= 100)) (PreH8 : (0 <= len)) (PreH9 : (len <= INT_MAX)) (PreH10 : (0 <= num1)) (PreH11 : (num1 <= INT_MAX)) (PreH12 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH13 : (0 <= num2)) (PreH14 : (num2 <= INT_MAX)) (PreH15 : (rows_well_formed_74 rows1 lst1_size )) (PreH16 : (rows_well_formed_74 rows2 lst2_size )) (PreH17 : (total_prefix_state_74 rows2 i num2 )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> lst2_pre)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst2_size)
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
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

Definition total_match_partial_solve_wit_1 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (num1: Z) (len: Z) (lst1_size: Z) (i: Z)  __default__List_Z (PreH1 : (i < lst1_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size)) (PreH4 : (0 <= lst1_size)) (PreH5 : (lst1_size <= 100)) (PreH6 : (0 <= len)) (PreH7 : (len <= INT_MAX)) (PreH8 : (0 <= num1)) (PreH9 : (num1 <= INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size )) (PreH11 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size rows1 )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows1 __default__List_Z)))) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst1_size) ” 
  &&  “ (0 <= lst1_size) ” 
  &&  “ (lst1_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ”
  &&  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
.

Definition total_match_partial_solve_wit_2_pure := 
(
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= lst1_size)) (PreH4 : (lst1_size <= 100)) (PreH5 : (0 <= len)) (PreH6 : (len <= INT_MAX)) (PreH7 : (0 <= num1)) (PreH8 : (num1 <= INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (total_prefix_state_74 rows1 i num1 )) (PreH11 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ”
) \/
(
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (PreH1 : (lst1_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (num1 >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (lst1_size >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < lst1_size)) (PreH10 : (0 <= lst1_size)) (PreH11 : (lst1_size <= 100)) (PreH12 : (0 <= len)) (PreH13 : (len <= INT_MAX)) (PreH14 : (0 <= num1)) (PreH15 : (num1 <= INT_MAX)) (PreH16 : (rows_well_formed_74 rows1 lst1_size )) (PreH17 : (total_prefix_state_74 rows1 i num1 )) (PreH18 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH19 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ”
).

Definition total_match_partial_solve_wit_2_pure_split_goal_1 := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (PreH1 : (lst1_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (num1 >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (lst1_size >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < lst1_size)) (PreH10 : (0 <= lst1_size)) (PreH11 : (lst1_size <= 100)) (PreH12 : (0 <= len)) (PreH13 : (len <= INT_MAX)) (PreH14 : (0 <= num1)) (PreH15 : (num1 <= INT_MAX)) (PreH16 : (rows_well_formed_74 rows1 lst1_size )) (PreH17 : (total_prefix_state_74 rows1 i num1 )) (PreH18 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH19 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ”
.

Definition total_match_partial_solve_wit_2_aux := 
forall (lst1_pre: Z) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (len: Z) (num1: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= lst1_size)) (PreH4 : (lst1_size <= 100)) (PreH5 : (0 <= len)) (PreH6 : (len <= INT_MAX)) (PreH7 : (0 <= num1)) (PreH8 : (num1 <= INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (total_prefix_state_74 rows1 i num1 )) (PreH11 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (0 <= lst1_size) ” 
  &&  “ (lst1_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
  &&  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition total_match_partial_solve_wit_2 := total_match_partial_solve_wit_2_pure -> total_match_partial_solve_wit_2_aux.

Definition total_match_partial_solve_wit_3 := 
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z)  __default__List_Z (PreH1 : (i < lst2_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size)) (PreH4 : (0 <= lst2_size)) (PreH5 : (lst2_size <= 100)) (PreH6 : (0 <= len)) (PreH7 : (len <= INT_MAX)) (PreH8 : (0 <= num1)) (PreH9 : (num1 <= INT_MAX)) (PreH10 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH11 : (0 <= num2)) (PreH12 : (num2 <= INT_MAX)) (PreH13 : (rows_well_formed_74 rows1 lst1_size )) (PreH14 : (rows_well_formed_74 rows2 lst2_size )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharPtrArray2.full lst1_pre lst1_size rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows2 __default__List_Z)))) ” 
  &&  “ (i < lst2_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst2_size) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (lst2_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num1 = (rows_total_len_z_74 (rows1))) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ”
  &&  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (CharPtrArray2.full lst1_pre lst1_size rows1 )
.

Definition total_match_partial_solve_wit_4_pure := 
(
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= lst2_size)) (PreH4 : (lst2_size <= 100)) (PreH5 : (0 <= len)) (PreH6 : (len <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (total_prefix_state_74 rows2 i num2 )) (PreH11 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
) \/
(
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (PreH1 : (lst2_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (num2 >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (lst2_size >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < lst2_size)) (PreH10 : (0 <= lst2_size)) (PreH11 : (lst2_size <= 100)) (PreH12 : (0 <= len)) (PreH13 : (len <= INT_MAX)) (PreH14 : (0 <= num2)) (PreH15 : (num2 <= INT_MAX)) (PreH16 : (rows_well_formed_74 rows2 lst2_size )) (PreH17 : (total_prefix_state_74 rows2 i num2 )) (PreH18 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH19 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
).

Definition total_match_partial_solve_wit_4_pure_split_goal_1 := 
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (PreH1 : (lst2_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (num2 >= INT_MIN)) (PreH4 : (len >= INT_MIN)) (PreH5 : (lst2_size >= INT_MIN)) (PreH6 : (i >= INT_MIN)) (PreH7 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH8 : (0 <= i)) (PreH9 : (i < lst2_size)) (PreH10 : (0 <= lst2_size)) (PreH11 : (lst2_size <= 100)) (PreH12 : (0 <= len)) (PreH13 : (len <= INT_MAX)) (PreH14 : (0 <= num2)) (PreH15 : (num2 <= INT_MAX)) (PreH16 : (rows_well_formed_74 rows2 lst2_size )) (PreH17 : (total_prefix_state_74 rows2 i num2 )) (PreH18 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH19 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
.

Definition total_match_partial_solve_wit_4_aux := 
forall (lst2_pre: Z) (rows2: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= lst2_size)) (PreH4 : (lst2_size <= 100)) (PreH5 : (0 <= len)) (PreH6 : (len <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (total_prefix_state_74 rows2 i num2 )) (PreH11 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH12 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst2_size) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (lst2_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
  &&  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition total_match_partial_solve_wit_4 := total_match_partial_solve_wit_4_pure -> total_match_partial_solve_wit_4_aux.

Definition total_match_partial_solve_wit_5 := 
forall (lst2_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst1_size: Z) (num2: Z) (num1: Z) (len: Z) (lst2_size: Z) (i: Z) (PreH1 : (i >= lst2_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size)) (PreH4 : (0 <= lst2_size)) (PreH5 : (lst2_size <= 100)) (PreH6 : (0 <= len)) (PreH7 : (len <= INT_MAX)) (PreH8 : (0 <= num1)) (PreH9 : (num1 <= INT_MAX)) (PreH10 : (num1 = (rows_total_len_z_74 (rows1)))) (PreH11 : (0 <= num2)) (PreH12 : (num2 <= INT_MAX)) (PreH13 : (rows_well_formed_74 rows1 lst1_size )) (PreH14 : (rows_well_formed_74 rows2 lst2_size )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharPtrArray2.full lst1_pre lst1_size rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
|--
  “ (i >= lst2_size) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst2_size) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (lst2_size <= 100) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num1 = (rows_total_len_z_74 (rows1))) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size rows2 )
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
Axiom proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Axiom proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Axiom proof_of_total_match_partial_solve_wit_1 : total_match_partial_solve_wit_1.
Axiom proof_of_total_match_partial_solve_wit_2_pure : total_match_partial_solve_wit_2_pure.
Axiom proof_of_total_match_partial_solve_wit_2 : total_match_partial_solve_wit_2.
Axiom proof_of_total_match_partial_solve_wit_3 : total_match_partial_solve_wit_3.
Axiom proof_of_total_match_partial_solve_wit_4_pure : total_match_partial_solve_wit_4_pure.
Axiom proof_of_total_match_partial_solve_wit_4 : total_match_partial_solve_wit_4.
Axiom proof_of_total_match_partial_solve_wit_5 : total_match_partial_solve_wit_5.

End VC_Correct.
