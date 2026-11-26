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
Require Import SimpleC.EE.CAV.verify_20260629_202406v_p012_longest.string_lib.
Require Import p012_longest.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.

(*----- Function p012_longest -----*)

Definition p012_longest_safety_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p012_longest_safety_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> (( &( "p012_longest_empty" ) ) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p012_longest_safety_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> (( &( "p012_longest_empty" ) ) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p012_longest_safety_wit_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "out" ) )) # Ptr  |-> (( &( "p012_longest_empty" ) ) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p012_longest_safety_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p012_longest_safety_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (best: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p012_longest_entail_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((-1) <= (-1)) ” 
  &&  “ ((-1) < INT_MAX) ”
  &&  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition p012_longest_entail_wit_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : ((-1) <= best)) (PreH6 : (best < INT_MAX)) ,
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
) \/
(
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
|--
  “ ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) ) ”
  &&  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (store_string row_ptr_2 (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
).

Definition p012_longest_entail_wit_2_split_goal_1 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
|--
  “ ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition p012_longest_entail_wit_2_split_goal_2 := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
|--
  “ (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) ) ”
.

Definition p012_longest_entail_wit_2_split_goal_spatial := 
forall (strings_size_pre: Z) (rows: (@list (@list Z))) (best: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < strings_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
|--
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (store_string row_ptr_2 (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
.

Definition p012_longest_entail_wit_3_1 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((-1) <= retval) ” 
  &&  “ (retval < INT_MAX) ”
  &&  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition p012_longest_entail_wit_3_1_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition p012_longest_entail_wit_3_2 := 
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ”
  &&  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
) \/
(
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
).

Definition p012_longest_entail_wit_3_2_split_goal_spatial := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (rows_well_formed_12 rows strings_size_pre )) (PreH6 : ((-1) <= best)) (PreH7 : (best < INT_MAX)) (PreH8 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH9 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
.

Definition p012_longest_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best: Z) (out: Z) (i_2: Z) (PreH1 : (i_2 >= strings_size_pre)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : ((-1) <= best)) (PreH6 : (best < INT_MAX)) ,
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (“ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (strings_size_pre = 0) ” 
  &&  “ (out = ( &( "p012_longest_empty" ) )) ”
  &&  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (EX (row_ptr: Z)  (i: Z) ,
  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (first_longest_index_12 rows i ) ” 
  &&  “ (out = row_ptr) ”
  &&  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) ))
.

Definition p012_longest_partial_solve_wit_1_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (best: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : ((-1) <= best)) (PreH5 : (best < INT_MAX)) (PreH6 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
.

Definition p012_longest_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (best: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : ((-1) <= best)) (PreH5 : (best < INT_MAX)) (PreH6 : (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )) (PreH7 : ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX)) ,
  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
|--
  “ (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((-1) <= best) ” 
  &&  “ (best < INT_MAX) ” 
  &&  “ (valid_string (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) ) ” 
  &&  “ ((string_length ((sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))))) < INT_MAX) ”
  &&  (store_string row_ptr (sublist (0) (((Zlength ((Znth (i) (rows) ((@nil Z))))) - 1 )) ((Znth (i) (rows) ((@nil Z))))) )
  **  (store_string ( &( "p012_longest_empty" ) ) (@nil Z) )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition p012_longest_partial_solve_wit_1 := p012_longest_partial_solve_wit_1_pure -> p012_longest_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.
Include ptr_array2_Strategy_Correct.

Axiom proof_of_p012_longest_safety_wit_1 : p012_longest_safety_wit_1.
Axiom proof_of_p012_longest_safety_wit_2 : p012_longest_safety_wit_2.
Axiom proof_of_p012_longest_safety_wit_3 : p012_longest_safety_wit_3.
Axiom proof_of_p012_longest_safety_wit_4 : p012_longest_safety_wit_4.
Axiom proof_of_p012_longest_safety_wit_5 : p012_longest_safety_wit_5.
Axiom proof_of_p012_longest_safety_wit_6 : p012_longest_safety_wit_6.
Axiom proof_of_p012_longest_entail_wit_1 : p012_longest_entail_wit_1.
Axiom proof_of_p012_longest_entail_wit_2 : p012_longest_entail_wit_2.
Axiom proof_of_p012_longest_entail_wit_3_1 : p012_longest_entail_wit_3_1.
Axiom proof_of_p012_longest_entail_wit_3_2 : p012_longest_entail_wit_3_2.
Axiom proof_of_p012_longest_return_wit_1 : p012_longest_return_wit_1.
Axiom proof_of_p012_longest_partial_solve_wit_1_pure : p012_longest_partial_solve_wit_1_pure.
Axiom proof_of_p012_longest_partial_solve_wit_1 : p012_longest_partial_solve_wit_1.

End VC_Correct.
