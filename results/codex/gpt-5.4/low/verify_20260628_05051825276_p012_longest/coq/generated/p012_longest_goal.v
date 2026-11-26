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
Require Import p012_longest.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function longest -----*)

Definition longest_safety_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre <= 100)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (problem_12_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre = 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition longest_safety_wit_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_safety_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition longest_safety_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "best_idx" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition longest_safety_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "best_idx" ) )) # Int  |-> (-1))
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_8 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> (-1))
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_9 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "len" ) )) # Int  |-> 0)
  **  ((( &( "best_idx" ) )) # Int  |-> (-1))
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition longest_safety_wit_10 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition longest_safety_wit_10_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition longest_safety_wit_10_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "best_idx" ) )) # Int  |-> i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_safety_wit_11 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition longest_safety_wit_11_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition longest_safety_wit_11_split_goal_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> retval)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition longest_entail_wit_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ”
  &&  emp
).

Definition longest_entail_wit_1_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre <> 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  TT && emp 
|--
  “ (longest_prefix_z_12 rows 0 (-1) (-1) ) ”
.

Definition longest_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (best: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (longest_prefix_z_12 rows i best_idx best )) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (best: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (longest_prefix_z_12 rows i best_idx best )) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition longest_entail_wit_3 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best: Z) (best_idx: Z) (i: Z) (PreH1 : (longest_prefix_z_12 rows i best_idx best )) (PreH2 : (rows_well_formed_12 rows strings_size_pre )) (PreH3 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (payload: (@list Z)) ,
  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z)))))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app (payload) ((cons (0) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best: Z) (best_idx: Z) (i: Z) (PreH1 : (0 <= (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH2 : (longest_prefix_z_12 rows i best_idx best )) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (problem_12_pre_z rows )) ,
  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (payload: (@list Z)) ,
  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app (payload) ((cons (0) ((@nil Z))))) )
).

Definition longest_entail_wit_4_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i retval ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (0 <= ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH2 : (retval > best)) (PreH3 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (longest_prefix_z_12 rows i best_idx best )) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i retval ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_entail_wit_4_1_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (0 <= ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH2 : (retval > best)) (PreH3 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (longest_prefix_z_12 rows i best_idx best )) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) i retval ) ”
.

Definition longest_entail_wit_4_1_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (0 <= ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH2 : (retval > best)) (PreH3 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (longest_prefix_z_12 rows i best_idx best )) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_entail_wit_4_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH3 : (longest_prefix_z_12 rows i best_idx best )) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (0 <= ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH2 : (retval <= best)) (PreH3 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (longest_prefix_z_12 rows i best_idx best )) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition longest_entail_wit_4_2_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (0 <= ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH2 : (retval <= best)) (PreH3 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (longest_prefix_z_12 rows i best_idx best )) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (longest_prefix_z_12 rows (i + 1 ) best_idx best ) ”
.

Definition longest_entail_wit_4_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (retval: Z) (PreH1 : (0 <= ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH2 : (retval <= best)) (PreH3 : (retval = (row_len_z_12 ((Znth (i) (rows) ((@nil Z))))))) (PreH4 : (longest_prefix_z_12 rows i best_idx best )) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : (problem_12_pre_z rows )) (PreH7 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition longest_entail_wit_5 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (best: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (longest_prefix_z_12 rows i best_idx best )) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (best_idx: Z) (best: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (longest_prefix_z_12 rows i best_idx best )) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (longest_prefix_z_12 rows strings_size_pre best_idx best ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) )
).

Definition longest_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best_idx_2: Z) (best: Z) (PreH1 : (0 < strings_size_pre)) (PreH2 : (0 <= best_idx_2)) (PreH3 : (best_idx_2 < strings_size_pre)) (PreH4 : (longest_prefix_z_12 rows strings_size_pre best_idx_2 best )) (PreH5 : (problem_12_pre_z rows )) (PreH6 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx_2 row_ptr rows )
  **  (((strings_pre + (best_idx_2 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))) (Znth (best_idx_2) (rows) ((@nil Z))) )
|--
  (“ (strings_size_pre = 0) ” 
  &&  “ (row_ptr = 0) ” 
  &&  “ (problem_12_spec_none_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (EX (row_ptr_2: Z)  (best_idx: Z) ,
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (row_ptr = row_ptr_2) ” 
  &&  “ (problem_12_spec_some_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr_2 rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (CharArray.full row_ptr_2 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
.

Definition longest_return_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (strings_size_pre = 0)) (PreH2 : (0 <= strings_size_pre)) (PreH3 : (strings_size_pre <= 100)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (problem_12_pre_z rows )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (“ (strings_size_pre = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (problem_12_spec_none_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (EX (row_ptr: Z)  (best_idx: Z) ,
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (0 = row_ptr) ” 
  &&  “ (problem_12_spec_some_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
.

Definition longest_partial_solve_wit_1_pure := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (len: Z) (best: Z) (best_idx: Z) (i: Z) (PreH1 : (longest_prefix_z_12 rows i best_idx best )) (PreH2 : (rows_well_formed_12 rows strings_size_pre )) (PreH3 : (problem_12_pre_z rows )) (PreH4 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app (payload) ((cons (0) ((@nil Z))))) )
|--
  “ ((app (payload) ((cons (0) ((@nil Z))))) = (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (len: Z) (best: Z) (best_idx: Z) (i: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (best <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (strings_size_pre >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (best >= INT_MIN)) (PreH10 : (len >= INT_MIN)) (PreH11 : (0 <= ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH12 : (longest_prefix_z_12 rows i best_idx best )) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app (payload) ((cons (0) ((@nil Z))))) )
|--
  “ ((app (payload) ((cons (0) ((@nil Z))))) = (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
).

Definition longest_partial_solve_wit_1_pure_split_goal_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (len: Z) (best: Z) (best_idx: Z) (i: Z) (PreH1 : (strings_size_pre <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (best_idx <= INT_MAX)) (PreH4 : (best <= INT_MAX)) (PreH5 : (len <= INT_MAX)) (PreH6 : (strings_size_pre >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (best_idx >= INT_MIN)) (PreH9 : (best >= INT_MIN)) (PreH10 : (len >= INT_MIN)) (PreH11 : (0 <= ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ))) (PreH12 : (longest_prefix_z_12 rows i best_idx best )) (PreH13 : (rows_well_formed_12 rows strings_size_pre )) (PreH14 : (problem_12_pre_z rows )) (PreH15 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "len" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "best_idx" ) )) # Int  |-> best_idx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app (payload) ((cons (0) ((@nil Z))))) )
|--
  “ ((app (payload) ((cons (0) ((@nil Z))))) = (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ”
.

Definition longest_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (payload: (@list Z)) (best: Z) (best_idx: Z) (i: Z) (PreH1 : (longest_prefix_z_12 rows i best_idx best )) (PreH2 : (rows_well_formed_12 rows strings_size_pre )) (PreH3 : (problem_12_pre_z rows )) (PreH4 : ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z))))))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app (payload) ((cons (0) ((@nil Z))))) )
|--
  “ ((app (payload) ((cons (0) ((@nil Z))))) = (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (longest_prefix_z_12 rows i best_idx best ) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (problem_12_pre_z rows ) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (app (payload) ((cons (0) ((@nil Z)))))) ”
  &&  (CharArray.full row_ptr ((row_len_z_12 ((Znth (i) (rows) ((@nil Z))))) + 1 ) (app ((row_payload_z_12 ((Znth (i) (rows) ((@nil Z)))))) ((cons (0) ((@nil Z))))) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition longest_partial_solve_wit_1 := longest_partial_solve_wit_1_pure -> longest_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_longest_safety_wit_1 : longest_safety_wit_1.
Axiom proof_of_longest_safety_wit_2 : longest_safety_wit_2.
Axiom proof_of_longest_safety_wit_3 : longest_safety_wit_3.
Axiom proof_of_longest_safety_wit_4 : longest_safety_wit_4.
Axiom proof_of_longest_safety_wit_5 : longest_safety_wit_5.
Axiom proof_of_longest_safety_wit_6 : longest_safety_wit_6.
Axiom proof_of_longest_safety_wit_7 : longest_safety_wit_7.
Axiom proof_of_longest_safety_wit_8 : longest_safety_wit_8.
Axiom proof_of_longest_safety_wit_9 : longest_safety_wit_9.
Axiom proof_of_longest_safety_wit_10 : longest_safety_wit_10.
Axiom proof_of_longest_safety_wit_11 : longest_safety_wit_11.
Axiom proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Axiom proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Axiom proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Axiom proof_of_longest_entail_wit_4_1 : longest_entail_wit_4_1.
Axiom proof_of_longest_entail_wit_4_2 : longest_entail_wit_4_2.
Axiom proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Axiom proof_of_longest_return_wit_1 : longest_return_wit_1.
Axiom proof_of_longest_return_wit_2 : longest_return_wit_2.
Axiom proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Axiom proof_of_longest_partial_solve_wit_1 : longest_partial_solve_wit_1.

End VC_Correct.
