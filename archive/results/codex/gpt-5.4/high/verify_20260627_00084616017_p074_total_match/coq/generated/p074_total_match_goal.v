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
Require Import SimpleC.EE.CAV.verify_20260627_00084616017_p074_total_match.deps.p074_total_match.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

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
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 i num1 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num1 + len )) ”
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 i num1 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num1 + len )) ”
).

Definition total_match_safety_wit_6_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 i num1 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ ((num1 + len ) <= INT_MAX) ”
.

Definition total_match_safety_wit_6_split_goal_2 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 i num1 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ ((INT_MIN) <= (num1 + len )) ”
.

Definition total_match_safety_wit_7 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst1_size: Z) (num2: Z) (cur: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 (i + 1 ) num1 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size )) (PreH8 : (rows_well_formed_74 rows2 lst2_size )) (PreH9 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition total_match_safety_wit_8 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (lst1_size: Z) (num2: Z) (cur: Z) (len: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH2 : (num2 = 0)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (rows_well_formed_74 rows1 lst1_size )) (PreH6 : (rows_well_formed_74 rows2 lst2_size )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition total_match_safety_wit_9 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num2 + len )) ”
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (num2 + len )) ”
).

Definition total_match_safety_wit_9_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ ((num2 + len ) <= INT_MAX) ”
.

Definition total_match_safety_wit_9_split_goal_2 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (num2 + len )) ”
.

Definition total_match_safety_wit_10 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst2_size: Z) (cur: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 (i + 1 ) num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size )) (PreH8 : (rows_well_formed_74 rows2 lst2_size )) (PreH9 : (problem_74_pre_z rows1 rows2 )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst2_size" ) )) # Int  |-> lst2_size)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "num1" ) )) # Int  |-> num1)
  **  ((( &( "lst1_size" ) )) # Int  |-> lst1_size)
  **  ((( &( "num2" ) )) # Int  |-> num2)
  **  ((( &( "lst1" ) )) # Ptr  |-> lst1)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  ((( &( "lst2" ) )) # Ptr  |-> lst2)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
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
  &&  “ (0 = 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 0 0 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size_pre ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size_pre ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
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
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2: Z) (lst1: Z) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (PreH1 : (i < lst1_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (total_prefix_state_74 rows1 i num1 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
  &&  (CharArray.full row_ptr_2 ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
).

Definition total_match_entail_wit_2_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (total_prefix_state_74 rows1 i num1 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ”
.

Definition total_match_entail_wit_2_split_goal_2 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (total_prefix_state_74 rows1 i num1 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ”
.

Definition total_match_entail_wit_2_split_goal_3 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (total_prefix_state_74 rows1 i num1 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ”
.

Definition total_match_entail_wit_2_split_goal_spatial := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows1 __default__List_Z))))) (PreH2 : (i < lst1_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst1_size)) (PreH5 : (num2 = 0)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (total_prefix_state_74 rows1 i num1 )) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows1 __default__List_Z))) (Znth i rows1 __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
.

Definition total_match_entail_wit_3 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst1: Z) (lst2_size: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 i num1 )) (PreH7 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH8 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) (PreH9 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
.

Definition total_match_entail_wit_4 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst1: Z) (lst2_size: Z) (lst2: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition total_match_entail_wit_4_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (problem_74_pre_z rows1 rows2 ) ”
.

Definition total_match_entail_wit_4_split_goal_2 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (rows_well_formed_74 rows2 lst2_size ) ”
.

Definition total_match_entail_wit_4_split_goal_3 := 
forall (rows1: (@list (@list Z))) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (rows_well_formed_74 rows1 lst1_size ) ”
.

Definition total_match_entail_wit_4_split_goal_4 := 
forall (rows1: (@list (@list Z))) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition total_match_entail_wit_5 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 i num1 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (PreH1 : (0 <= ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
).

Definition total_match_entail_wit_5_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (PreH1 : (0 <= ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (total_prefix_state_74 rows1 (i + 1 ) (num1 + len ) ) ”
.

Definition total_match_entail_wit_5_split_goal_spatial := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (PreH1 : (0 <= ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))))) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  (CharPtrArray2.full lst1 lst1_size rows1 )
.

Definition total_match_entail_wit_6 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 (i + 1 ) num1 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size )) (PreH8 : (rows_well_formed_74 rows2 lst2_size )) (PreH9 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst1_size) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 (i + 1 ) num1 ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
.

Definition total_match_entail_wit_7 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2: Z) (lst1: Z) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (PreH1 : (i >= lst1_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (PreH1 : (i >= lst1_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows1 lst1_size num1 ) ”
  &&  emp
).

Definition total_match_entail_wit_7_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2_size: Z) (num1: Z) (len: Z) (num2: Z) (lst1_size: Z) (i: Z) (PreH1 : (i >= lst1_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst1_size)) (PreH4 : (num2 = 0)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (total_prefix_state_74 rows1 i num1 )) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows1 lst1_size num1 ) ”
.

Definition total_match_entail_wit_8 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (lst1_size: Z) (num2: Z) (len: Z) (lst2_size: Z) (lst1: Z) (lst2: Z) (PreH1 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH2 : (num2 = 0)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (rows_well_formed_74 rows1 lst1_size )) (PreH6 : (rows_well_formed_74 rows2 lst2_size )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= lst2_size) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 0 num2 ) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (lst1_size: Z) (num2: Z) (len: Z) (lst2_size: Z) (PreH1 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH2 : (num2 = 0)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (rows_well_formed_74 rows1 lst1_size )) (PreH6 : (rows_well_formed_74 rows2 lst2_size )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 0 num2 ) ” 
  &&  “ (0 <= lst2_size) ”
  &&  emp
).

Definition total_match_entail_wit_8_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (lst1_size: Z) (num2: Z) (len: Z) (lst2_size: Z) (PreH1 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH2 : (num2 = 0)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (rows_well_formed_74 rows1 lst1_size )) (PreH6 : (rows_well_formed_74 rows2 lst2_size )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 0 num2 ) ”
.

Definition total_match_entail_wit_8_split_goal_2 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (lst1_size: Z) (num2: Z) (len: Z) (lst2_size: Z) (PreH1 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH2 : (num2 = 0)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (rows_well_formed_74 rows1 lst1_size )) (PreH6 : (rows_well_formed_74 rows2 lst2_size )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (0 <= lst2_size) ”
.

Definition total_match_entail_wit_9 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2: Z) (lst1: Z) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (PreH1 : (i < lst2_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size)) (PreH4 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < lst2_size) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
  &&  (CharArray.full row_ptr_2 ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
).

Definition total_match_entail_wit_9_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ”
.

Definition total_match_entail_wit_9_split_goal_2 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ”
.

Definition total_match_entail_wit_9_split_goal_3 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ”
.

Definition total_match_entail_wit_9_split_goal_spatial := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows2 __default__List_Z))))) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst2_size)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows2 __default__List_Z))) (Znth i rows2 __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
.

Definition total_match_entail_wit_10 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH8 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) (PreH9 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
.

Definition total_match_entail_wit_11 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) ,
  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (problem_74_pre_z rows1 rows2 ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (0 <= retval) ”
  &&  emp
).

Definition total_match_entail_wit_11_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (problem_74_pre_z rows1 rows2 ) ”
.

Definition total_match_entail_wit_11_split_goal_2 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (rows_well_formed_74 rows2 lst2_size ) ”
.

Definition total_match_entail_wit_11_split_goal_3 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (rows_well_formed_74 rows1 lst1_size ) ”
.

Definition total_match_entail_wit_11_split_goal_4 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (retval: Z) (PreH1 : (retval = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH9 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) (PreH10 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) ,
  TT && emp 
|--
  “ (0 <= retval) ”
.

Definition total_match_entail_wit_12 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst2: Z) (PreH1 : (0 <= ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ”
  &&  (CharPtrArray2.full lst2 lst2_size rows2 )
).

Definition total_match_entail_wit_12_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst2: Z) (PreH1 : (0 <= ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (total_prefix_state_74 rows2 (i + 1 ) (num2 + len ) ) ”
.

Definition total_match_entail_wit_12_split_goal_spatial := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst2: Z) (PreH1 : (0 <= ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst2_size)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH7 : (total_prefix_state_74 rows2 i num2 )) (PreH8 : (len = (row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))))) (PreH9 : (rows_well_formed_74 rows1 lst1_size )) (PreH10 : (rows_well_formed_74 rows2 lst2_size )) (PreH11 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  (CharPtrArray2.full lst2 lst2_size rows2 )
.

Definition total_match_entail_wit_13 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 (i + 1 ) num2 )) (PreH7 : (rows_well_formed_74 rows1 lst1_size )) (PreH8 : (rows_well_formed_74 rows2 lst2_size )) (PreH9 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst2_size) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 (i + 1 ) num2 ) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
.

Definition total_match_entail_wit_14 := 
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (lst2: Z) (lst1: Z) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (PreH1 : (i >= lst2_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size)) (PreH4 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 lst2_size num2 ) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
) \/
(
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (PreH1 : (i >= lst2_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size)) (PreH4 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 lst2_size num2 ) ”
  &&  emp
).

Definition total_match_entail_wit_14_split_goal_1 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (len: Z) (num2: Z) (lst1_size: Z) (num1: Z) (lst2_size: Z) (i: Z) (PreH1 : (i >= lst2_size)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst2_size)) (PreH4 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH5 : (total_prefix_state_74 rows2 i num2 )) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : (rows_well_formed_74 rows1 lst1_size )) (PreH9 : (rows_well_formed_74 rows2 lst2_size )) (PreH10 : (problem_74_pre_z rows1 rows2 )) ,
  TT && emp 
|--
  “ (total_prefix_state_74 rows2 lst2_size num2 ) ”
.

Definition total_match_return_wit_1 := 
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (lst1_size: Z) (num2: Z) (lst2_size: Z) (len: Z) (lst1: Z) (lst2: Z) (retval: Z) (PreH1 : (num1 <= num2)) (PreH2 : (retval <> 0)) (PreH3 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH4 : (total_prefix_state_74 rows2 lst2_size num2 )) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (rows_well_formed_74 rows1 lst1_size )) (PreH8 : (rows_well_formed_74 rows2 lst2_size )) (PreH9 : (problem_74_pre_z rows1 rows2 )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> lst1)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst1_size)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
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
forall (lst2_size_pre: Z) (lst2_pre: Z) (lst1_size_pre: Z) (lst1_pre: Z) (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (lst1_size: Z) (num2: Z) (lst2_size: Z) (len: Z) (lst1: Z) (lst2: Z) (retval: Z) (PreH1 : (num1 > num2)) (PreH2 : (retval <> 0)) (PreH3 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH4 : (total_prefix_state_74 rows2 lst2_size num2 )) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : (rows_well_formed_74 rows1 lst1_size )) (PreH8 : (rows_well_formed_74 rows2 lst2_size )) (PreH9 : (problem_74_pre_z rows1 rows2 )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> lst2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst2_size)
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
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
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst1_size: Z) (num2: Z) (len: Z) (num1: Z) (lst1: Z) (lst2_size: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst1_size)) (PreH3 : (num2 = 0)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : (total_prefix_state_74 rows1 i num1 )) (PreH7 : (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) )) (PreH8 : ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX)) (PreH9 : ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))))))) ,
  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst1_size) ” 
  &&  “ (num2 = 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 i num1 ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows1) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Znth (i) (rows1) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows1) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows1) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i lst1 lst1_size i row_ptr rows1 )
  **  (((lst1 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
.

Definition total_match_partial_solve_wit_2 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (row_ptr: Z) (i: Z) (lst2_size: Z) (len: Z) (num1: Z) (lst1_size: Z) (num2: Z) (lst1: Z) (lst2: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst2_size)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH6 : (total_prefix_state_74 rows2 i num2 )) (PreH7 : (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) )) (PreH8 : ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX)) (PreH9 : ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))))))) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= i) ” 
  &&  “ (i < lst2_size) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 i num2 ) ” 
  &&  “ (valid_string (row_payload_z_74 ((Znth (i) (rows2) ((@nil Z))))) ) ” 
  &&  “ ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) < INT_MAX) ” 
  &&  “ ((Znth (i) (rows2) ((@nil Z))) = (c_string ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))))) ”
  &&  (CharArray.full row_ptr ((row_len_z_74 ((Znth (i) (rows2) ((@nil Z))))) + 1 ) (app ((row_payload_z_74 ((Znth (i) (rows2) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.missing_i lst2 lst2_size i row_ptr rows2 )
  **  (((lst2 + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition total_match_partial_solve_wit_3 := 
forall (rows2: (@list (@list Z))) (rows1: (@list (@list Z))) (num1: Z) (lst1_size: Z) (num2: Z) (lst2_size: Z) (len: Z) (lst1: Z) (lst2: Z) (PreH1 : (total_prefix_state_74 rows1 lst1_size num1 )) (PreH2 : (total_prefix_state_74 rows2 lst2_size num2 )) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : (rows_well_formed_74 rows1 lst1_size )) (PreH6 : (rows_well_formed_74 rows2 lst2_size )) (PreH7 : (problem_74_pre_z rows1 rows2 )) ,
  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
|--
  “ (total_prefix_state_74 rows1 lst1_size num1 ) ” 
  &&  “ (total_prefix_state_74 rows2 lst2_size num2 ) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (rows_well_formed_74 rows1 lst1_size ) ” 
  &&  “ (rows_well_formed_74 rows2 lst2_size ) ” 
  &&  “ (problem_74_pre_z rows1 rows2 ) ”
  &&  (CharPtrArray2.full lst1 lst1_size rows1 )
  **  (CharPtrArray2.full lst2 lst2_size rows2 )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.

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
Axiom proof_of_total_match_partial_solve_wit_1 : total_match_partial_solve_wit_1.
Axiom proof_of_total_match_partial_solve_wit_2 : total_match_partial_solve_wit_2.
Axiom proof_of_total_match_partial_solve_wit_3 : total_match_partial_solve_wit_3.

End VC_Correct.
