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
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH15 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num1 + len )) ”
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH15 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num1 + len )) ”
).

Definition total_match_safety_wit_6_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH15 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ”
.

Definition total_match_safety_wit_6_split_goal_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH15 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((INT_MIN) <= (num1 + len )) ”
.

Definition total_match_safety_wit_7 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (cur: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (problem_74_pre_z rows1 rows2 )) (PreH11 : (total_prefix_state_74 rows1 (i + 1 ) num1 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition total_match_safety_wit_8 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (cur: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= num1)) (PreH2 : (num1 <= INT_MAX)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (problem_74_pre_z rows1 rows2 )) (PreH9 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_9 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) (PreH15 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH17 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num2 + len )) ”
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) (PreH15 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH17 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num2 + len )) ”
).

Definition total_match_safety_wit_9_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) (PreH15 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH17 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ”
.

Definition total_match_safety_wit_9_split_goal_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) (PreH15 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH17 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (num2 + len )) ”
.

Definition total_match_safety_wit_10 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (cur: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH13 : (total_prefix_state_74 rows2 (i + 1 ) num2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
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
  &&  “ (0 <= INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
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
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (PreH1 : (i < lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows1) ((@nil Z))))) (Znth (i) (rows1) ((@nil Z))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 )) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows1) ((@nil Z))))) (Znth (i) (rows1) ((@nil Z))) )
).

Definition total_match_entail_wit_2_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ”
.

Definition total_match_entail_wit_2_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
.

Definition total_match_entail_wit_2_split_goal_3 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 )) ”
.

Definition total_match_entail_wit_2_split_goal_4 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ”
.

Definition total_match_entail_wit_2_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows1) ((@nil Z))))) (Znth (i) (rows1) ((@nil Z))) )
.

Definition total_match_entail_wit_3 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (problem_74_pre_z rows1 rows2 )) (PreH11 : (total_prefix_state_74 rows1 i num1 )) (PreH12 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH13 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH15 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows1) ((@nil Z))))) (Znth (i) (rows1) ((@nil Z))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows1) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH15 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH16 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows1) ((@nil Z))))) (Znth (i) (rows1) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
).

Definition total_match_entail_wit_3_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows1) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH15 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH16 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows1) ((@nil Z))))) (Znth (i) (rows1) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
.

Definition total_match_entail_wit_4 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH17 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
  &&  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH17 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ”
  &&  emp
).

Definition total_match_entail_wit_4_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH17 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (retval < INT_MAX) ”
.

Definition total_match_entail_wit_4_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH17 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition total_match_entail_wit_4_split_goal_3 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst1_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (num2 = 0)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH17 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ”
.

Definition total_match_entail_wit_5 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) (PreH13 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH14 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH15 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size_pre) ” 
  &&  “ (0 <= (num1 + len )) ” 
  &&  “ ((num1 + len ) <= INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ” 
  &&  “ ((num1 + len ) <= INT_MAX) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
).

Definition total_match_entail_wit_5_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ”
.

Definition total_match_entail_wit_5_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num1 + len ) <= INT_MAX) ”
.

Definition total_match_entail_wit_5_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 i num1 )) (PreH14 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
.

Definition total_match_entail_wit_6 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (problem_74_pre_z rows1 rows2 )) (PreH11 : (total_prefix_state_74 rows1 (i + 1 ) num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst1_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 (i + 1 ) num1 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Definition total_match_entail_wit_7 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ”
  &&  emp
).

Definition total_match_entail_wit_7_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (PreH1 : (i >= lst1_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (num2 = 0)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 i num1 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ”
.

Definition total_match_entail_wit_8 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= num1)) (PreH2 : (num1 <= INT_MAX)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (problem_74_pre_z rows1 rows2 )) (PreH9 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= lst2_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 0 num2 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= num1)) (PreH2 : (num1 <= INT_MAX)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (problem_74_pre_z rows1 rows2 )) (PreH9 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 0 num2 ) ” 
  &&  “ (0 <= lst2_size_pre) ”
  &&  emp
).

Definition total_match_entail_wit_8_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= num1)) (PreH2 : (num1 <= INT_MAX)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (problem_74_pre_z rows1 rows2 )) (PreH9 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 0 num2 ) ”
.

Definition total_match_entail_wit_8_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= num1)) (PreH2 : (num1 <= INT_MAX)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH7 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH8 : (problem_74_pre_z rows1 rows2 )) (PreH9 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) ,
  TT && emp 
|--
  “ (0 <= lst2_size_pre) ”
.

Definition total_match_entail_wit_9 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (PreH1 : (i < lst2_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows2) ((@nil Z))))) (Znth (i) (rows2) ((@nil Z))) )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 )) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows2) ((@nil Z))))) (Znth (i) (rows2) ((@nil Z))) )
).

Definition total_match_entail_wit_9_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ”
.

Definition total_match_entail_wit_9_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
.

Definition total_match_entail_wit_9_split_goal_3 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 )) ”
.

Definition total_match_entail_wit_9_split_goal_4 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ”
.

Definition total_match_entail_wit_9_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  (CharArray.full row_ptr_2 (Zlength ((Znth (i) (rows2) ((@nil Z))))) (Znth (i) (rows2) ((@nil Z))) )
.

Definition total_match_entail_wit_10 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH13 : (total_prefix_state_74 rows2 i num2 )) (PreH14 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH17 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows2) ((@nil Z))))) (Znth (i) (rows2) ((@nil Z))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows2) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) (PreH15 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH17 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH18 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows2) ((@nil Z))))) (Znth (i) (rows2) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
).

Definition total_match_entail_wit_10_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows2) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) (PreH15 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH17 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH18 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows2) ((@nil Z))))) (Znth (i) (rows2) ((@nil Z))) )
|--
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
.

Definition total_match_entail_wit_11 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH19 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH19 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (retval < INT_MAX) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ”
  &&  emp
).

Definition total_match_entail_wit_11_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH19 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (retval < INT_MAX) ”
.

Definition total_match_entail_wit_11_split_goal_2 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH19 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition total_match_entail_wit_11_split_goal_3 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst2_size_pre)) (PreH5 : (0 <= num1)) (PreH6 : (num1 <= INT_MAX)) (PreH7 : (0 <= num2)) (PreH8 : (num2 <= INT_MAX)) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH19 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  TT && emp 
|--
  “ (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ”
.

Definition total_match_entail_wit_12 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) (PreH15 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH16 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH17 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= (num2 + len )) ” 
  &&  “ ((num2 + len ) <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ” 
  &&  “ ((num2 + len ) <= INT_MAX) ”
  &&  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
).

Definition total_match_entail_wit_12_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ”
.

Definition total_match_entail_wit_12_split_goal_2 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((num2 + len ) <= INT_MAX) ”
.

Definition total_match_entail_wit_12_split_goal_spatial := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH9 : (0 <= len)) (PreH10 : (len < INT_MAX)) (PreH11 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH12 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH13 : (problem_74_pre_z rows1 rows2 )) (PreH14 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH15 : (total_prefix_state_74 rows2 i num2 )) (PreH16 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH17 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH18 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Definition total_match_entail_wit_13 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH13 : (total_prefix_state_74 rows2 (i + 1 ) num2 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst2_size_pre) ” 
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 (i + 1 ) num2 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Definition total_match_entail_wit_14 := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (PreH1 : (i >= lst2_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 lst2_size_pre num2 ) ”
  &&  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
) \/
(
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (PreH1 : (i >= lst2_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 lst2_size_pre num2 ) ”
  &&  emp
).

Definition total_match_entail_wit_14_split_goal_1 := 
forall (lst2_size_pre: Z) (lst1_size_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (num1: Z) (i: Z) (PreH1 : (i >= lst2_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size_pre)) (PreH4 : (0 <= num1)) (PreH5 : (num1 <= INT_MAX)) (PreH6 : (0 <= num2)) (PreH7 : (num2 <= INT_MAX)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH11 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH12 : (problem_74_pre_z rows1 rows2 )) (PreH13 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH14 : (total_prefix_state_74 rows2 i num2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 lst2_size_pre num2 ) ”
.

Definition total_match_return_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (num1 <= num2)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH13 : (total_prefix_state_74 rows2 lst2_size_pre num2 )) ,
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
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len: Z) (retval: Z) (PreH1 : (num1 > num2)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH13 : (total_prefix_state_74 rows2 lst2_size_pre num2 )) ,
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
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (problem_74_pre_z rows1 rows2 )) (PreH11 : (total_prefix_state_74 rows1 i num1 )) (PreH12 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH13 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH15 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ”
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (num2 <= INT_MAX)) (PreH3 : (lst2_size_pre <= INT_MAX)) (PreH4 : (lst1_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len >= INT_MIN)) (PreH7 : (num2 >= INT_MIN)) (PreH8 : (num1 >= INT_MIN)) (PreH9 : (lst2_size_pre >= INT_MIN)) (PreH10 : (lst1_size_pre >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < lst1_size_pre)) (PreH15 : (0 <= num1)) (PreH16 : (num1 <= INT_MAX)) (PreH17 : (num2 = 0)) (PreH18 : (0 <= len)) (PreH19 : (len < INT_MAX)) (PreH20 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH21 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH22 : (problem_74_pre_z rows1 rows2 )) (PreH23 : (total_prefix_state_74 rows1 i num1 )) (PreH24 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH25 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH26 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH27 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ”
).

Definition total_match_partial_solve_wit_1_pure_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (num2 <= INT_MAX)) (PreH3 : (lst2_size_pre <= INT_MAX)) (PreH4 : (lst1_size_pre <= INT_MAX)) (PreH5 : (i <= INT_MAX)) (PreH6 : (len >= INT_MIN)) (PreH7 : (num2 >= INT_MIN)) (PreH8 : (num1 >= INT_MIN)) (PreH9 : (lst2_size_pre >= INT_MIN)) (PreH10 : (lst1_size_pre >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ))) (PreH13 : (0 <= i)) (PreH14 : (i < lst1_size_pre)) (PreH15 : (0 <= num1)) (PreH16 : (num1 <= INT_MAX)) (PreH17 : (num2 = 0)) (PreH18 : (0 <= len)) (PreH19 : (len < INT_MAX)) (PreH20 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH21 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH22 : (problem_74_pre_z rows1 rows2 )) (PreH23 : (total_prefix_state_74 rows1 i num1 )) (PreH24 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH25 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH26 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH27 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))) < INT_MAX) ”
.

Definition total_match_partial_solve_wit_1_aux := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH9 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH10 : (problem_74_pre_z rows1 rows2 )) (PreH11 : (total_prefix_state_74 rows1 i num1 )) (PreH12 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) (PreH13 : ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH14 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH15 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) ,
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
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows1) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1 )
  **  (((lst1_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
.

Definition total_match_partial_solve_wit_1 := total_match_partial_solve_wit_1_pure -> total_match_partial_solve_wit_1_aux.

Definition total_match_partial_solve_wit_2_pure := 
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH13 : (total_prefix_state_74 rows2 i num2 )) (PreH14 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH17 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
) \/
(
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (lst2_size_pre <= INT_MAX)) (PreH3 : (lst1_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (num2 >= INT_MIN)) (PreH7 : (num1 >= INT_MIN)) (PreH8 : (lst2_size_pre >= INT_MIN)) (PreH9 : (lst1_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i < lst2_size_pre)) (PreH14 : (0 <= num1)) (PreH15 : (num1 <= INT_MAX)) (PreH16 : (0 <= num2)) (PreH17 : (num2 <= INT_MAX)) (PreH18 : (0 <= len)) (PreH19 : (len < INT_MAX)) (PreH20 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH21 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH22 : (problem_74_pre_z rows1 rows2 )) (PreH23 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH24 : (total_prefix_state_74 rows2 i num2 )) (PreH25 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH26 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH27 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH28 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
).

Definition total_match_partial_solve_wit_2_pure_split_goal_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (len <= INT_MAX)) (PreH2 : (lst2_size_pre <= INT_MAX)) (PreH3 : (lst1_size_pre <= INT_MAX)) (PreH4 : (i <= INT_MAX)) (PreH5 : (len >= INT_MIN)) (PreH6 : (num2 >= INT_MIN)) (PreH7 : (num1 >= INT_MIN)) (PreH8 : (lst2_size_pre >= INT_MIN)) (PreH9 : (lst1_size_pre >= INT_MIN)) (PreH10 : (i >= INT_MIN)) (PreH11 : (0 <= ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ))) (PreH12 : (0 <= i)) (PreH13 : (i < lst2_size_pre)) (PreH14 : (0 <= num1)) (PreH15 : (num1 <= INT_MAX)) (PreH16 : (0 <= num2)) (PreH17 : (num2 <= INT_MAX)) (PreH18 : (0 <= len)) (PreH19 : (len < INT_MAX)) (PreH20 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH21 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH22 : (problem_74_pre_z rows1 rows2 )) (PreH23 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH24 : (total_prefix_state_74 rows2 i num2 )) (PreH25 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH26 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH27 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH28 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) + 1 ) (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1_pre)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size_pre)
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2_pre)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((string_length ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))) < INT_MAX) ”
.

Definition total_match_partial_solve_wit_2_aux := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size_pre)) (PreH3 : (0 <= num1)) (PreH4 : (num1 <= INT_MAX)) (PreH5 : (0 <= num2)) (PreH6 : (num2 <= INT_MAX)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH10 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH11 : (problem_74_pre_z rows1 rows2 )) (PreH12 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH13 : (total_prefix_state_74 rows2 i num2 )) (PreH14 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) (PreH15 : ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH16 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH17 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) ,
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
  &&  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ” 
  &&  “ ((Zlength ((Znth (i) (rows2) ((@nil Z))))) = ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 )) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )
  **  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2 )
  **  (((lst2_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition total_match_partial_solve_wit_2 := total_match_partial_solve_wit_2_pure -> total_match_partial_solve_wit_2_aux.

Definition total_match_partial_solve_wit_3 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (num2: Z) (len: Z) (PreH1 : (0 <= num1)) (PreH2 : (num1 <= INT_MAX)) (PreH3 : (0 <= num2)) (PreH4 : (num2 <= INT_MAX)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (rows_well_formed_74 rows1 lst1_size_pre )) (PreH8 : (rows_well_formed_74 rows2 lst2_size_pre )) (PreH9 : (problem_74_pre_z rows1 rows2 )) (PreH10 : (total_prefix_state_74 rows1 lst1_size_pre num1 )) (PreH11 : (total_prefix_state_74 rows2 lst2_size_pre num2 )) ,
  (CharPtrArray2.full lst1_pre lst1_size_pre rows1 )
  **  (CharPtrArray2.full lst2_pre lst2_size_pre rows2 )
|--
  “ (0 <= num1) ” 
  &&  “ (num1 <= INT_MAX) ” 
  &&  “ (0 <= num2) ” 
  &&  “ (num2 <= INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size_pre num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 lst2_size_pre num2 ) ”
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
Axiom proof_of_total_match_entail_wit_13 : total_match_entail_wit_13.
Axiom proof_of_total_match_entail_wit_14 : total_match_entail_wit_14.
Axiom proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Axiom proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Axiom proof_of_total_match_partial_solve_wit_1_pure : total_match_partial_solve_wit_1_pure.
Axiom proof_of_total_match_partial_solve_wit_1 : total_match_partial_solve_wit_1.
Axiom proof_of_total_match_partial_solve_wit_2_pure : total_match_partial_solve_wit_2_pure.
Axiom proof_of_total_match_partial_solve_wit_2 : total_match_partial_solve_wit_2.
Axiom proof_of_total_match_partial_solve_wit_3 : total_match_partial_solve_wit_3.

End VC_Correct.
