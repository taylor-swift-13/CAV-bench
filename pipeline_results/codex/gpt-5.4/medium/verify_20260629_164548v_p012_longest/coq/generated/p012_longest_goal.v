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

(*----- Function p012_longest -----*)

Definition p012_longest_safety_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p012_longest_safety_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition p012_longest_safety_wit_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p012_longest_safety_wit_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> (-1))
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p012_longest_safety_wit_5 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (i: Z) (cur: Z) (best: Z) (out: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length (str)))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (cur <> 0)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (i = 0)) (PreH10 : (best = (-1))) (PreH11 : (out = 0)) ,
  (store_string cur str )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p012_longest_safety_wit_6 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (best_idx: Z) (i: Z) (cur: Z) (best: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length (str)))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (cur <> 0)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (0 < i)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < i)) (PreH12 : ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 )))) ,
  (store_string cur str )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p012_longest_safety_wit_7 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (i: Z) (cur: Z) (best: Z) (out: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length (str)))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (cur <> 0)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (i = 0)) (PreH10 : (best = (-1))) (PreH11 : (out = 0)) ,
  (store_string cur str )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p012_longest_safety_wit_8 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (best_idx: Z) (row_ptr: Z) (i: Z) (cur: Z) (best: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length (str)))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (cur <> 0)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (0 < i)) (PreH10 : (0 <= best_idx)) (PreH11 : (best_idx < i)) (PreH12 : ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH13 : forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH14 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 )))) ,
  (store_string cur str )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p012_longest_entail_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= strings_size_pre)) (PreH2 : (strings_size_pre < INT_MAX)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (EX (best_idx: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < 0) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < 0) ” 
  &&  “ (((-1) + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < 0)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= ((-1) + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < ((-1) + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx 0 rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> 0)
  **  (CharArray.full 0 (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 = 0) ” 
  &&  “ ((-1) = (-1)) ” 
  &&  “ (0 = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition p012_longest_entail_wit_2_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (best: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (i = 0)) (PreH6 : (best = (-1))) (PreH7 : (out = 0)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (EX (best_idx: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < i) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx out rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> out)
  **  (CharArray.full out (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
  ||
  (“ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (i = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (out = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition p012_longest_entail_wit_2_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best: Z) (best_idx_2: Z) (i: Z) (PreH1 : (i < strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (0 < i)) (PreH6 : (0 <= best_idx_2)) (PreH7 : (best_idx_2 < i)) (PreH8 : ((best + 1 ) = (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH9 : forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) -> ((Zlength ((Znth (j_3) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH10 : forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < best_idx_2)) -> ((Zlength ((Znth (j_4) (rows) ((@nil Z))))) < (best + 1 )))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx_2 row_ptr rows )
  **  (((strings_pre + (best_idx_2 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))) (Znth (best_idx_2) (rows) ((@nil Z))) )
|--
  (EX (best_idx: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < i) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
  ||
  (“ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (i = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (row_ptr = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition p012_longest_entail_wit_3_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (i: Z) (best: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (i = 0)) (PreH5 : (best = (-1))) (PreH6 : (out = 0)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (EX (cur_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (i = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (out = 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (CharArray.full cur_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) ))
  ||
  (EX (cur_ptr: Z)  (best_idx: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < i) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (CharArray.full cur_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) ))
.

Definition p012_longest_entail_wit_3_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx_2: Z) (row_ptr: Z) (i: Z) (best: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (0 < i)) (PreH5 : (0 <= best_idx_2)) (PreH6 : (best_idx_2 < i)) (PreH7 : ((best + 1 ) = (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH8 : forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) -> ((Zlength ((Znth (j_3) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH9 : forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < best_idx_2)) -> ((Zlength ((Znth (j_4) (rows) ((@nil Z))))) < (best + 1 )))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx_2 row_ptr rows )
  **  (((strings_pre + (best_idx_2 * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))) (Znth (best_idx_2) (rows) ((@nil Z))) )
|--
  (EX (cur_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (i = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (row_ptr = 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (CharArray.full cur_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) ))
  ||
  (EX (cur_ptr: Z)  (best_idx: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < i) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (CharArray.full cur_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) ))
.

Definition p012_longest_entail_wit_4_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (best_idx_2: Z) (row_ptr: Z) (cur_ptr: Z) (i: Z) (best: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (0 < i)) (PreH5 : (0 <= best_idx_2)) (PreH6 : (best_idx_2 < i)) (PreH7 : ((best + 1 ) = (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH8 : forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) -> ((Zlength ((Znth (j_3) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH9 : forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < best_idx_2)) -> ((Zlength ((Znth (j_4) (rows) ((@nil Z))))) < (best + 1 )))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (CharArray.full cur_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (EX (str: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (cur_ptr <> 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (str))) ” 
  &&  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (row_ptr = 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr str ))
  ||
  (EX (best_idx: Z)  (str: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (cur_ptr <> 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (str))) ” 
  &&  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (0 < i) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr str ))
.

Definition p012_longest_entail_wit_4_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (cur_ptr: Z) (i: Z) (best: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (rows_well_formed_12 rows strings_size_pre )) (PreH4 : (i = 0)) (PreH5 : (best = (-1))) (PreH6 : (out = 0)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (CharArray.full cur_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (EX (str: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (cur_ptr <> 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (str))) ” 
  &&  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (out = 0) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr str ))
  ||
  (EX (best_idx: Z)  (str: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (cur_ptr <> 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (str))) ” 
  &&  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (0 < i) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur_ptr rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur_ptr)
  **  (store_string cur_ptr str ))
.

Definition p012_longest_entail_wit_5_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (i: Z) (cur: Z) (best: Z) (out: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length (str)))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (cur <> 0)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (i = 0)) (PreH10 : (best = (-1))) (PreH11 : (out = 0)) ,
  (store_string cur str )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (EX (best_idx: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < (i + 1 )) ” 
  &&  “ ((retval + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (retval + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (retval + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx cur rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (retval = (-1)) ” 
  &&  “ (cur = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition p012_longest_entail_wit_5_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (best_idx_2: Z) (i: Z) (cur: Z) (best: Z) (retval: Z) (PreH1 : (retval > best)) (PreH2 : (retval = (string_length (str)))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (cur <> 0)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (0 < i)) (PreH10 : (0 <= best_idx_2)) (PreH11 : (best_idx_2 < i)) (PreH12 : ((best + 1 ) = (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH13 : forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) -> ((Zlength ((Znth (j_3) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH14 : forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < best_idx_2)) -> ((Zlength ((Znth (j_4) (rows) ((@nil Z))))) < (best + 1 )))) ,
  (store_string cur str )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (EX (best_idx: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < (i + 1 )) ” 
  &&  “ ((retval + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (retval + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (retval + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx cur rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (CharArray.full cur (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (retval = (-1)) ” 
  &&  “ (cur = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition p012_longest_entail_wit_5_3 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (i: Z) (cur: Z) (best: Z) (out: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length (str)))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (cur <> 0)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (i = 0)) (PreH10 : (best = (-1))) (PreH11 : (out = 0)) ,
  (store_string cur str )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (EX (best_idx: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < (i + 1 )) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx out rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> out)
  **  (CharArray.full out (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (out = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition p012_longest_entail_wit_5_4 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (best_idx_2: Z) (row_ptr: Z) (i: Z) (cur: Z) (best: Z) (retval: Z) (PreH1 : (retval <= best)) (PreH2 : (retval = (string_length (str)))) (PreH3 : (0 <= i)) (PreH4 : (i < strings_size_pre)) (PreH5 : (cur <> 0)) (PreH6 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH7 : (valid_string str )) (PreH8 : ((string_length (str)) < INT_MAX)) (PreH9 : (0 < i)) (PreH10 : (0 <= best_idx_2)) (PreH11 : (best_idx_2 < i)) (PreH12 : ((best + 1 ) = (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH13 : forall (j_3: Z) , (((0 <= j_3) /\ (j_3 < i)) -> ((Zlength ((Znth (j_3) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH14 : forall (j_4: Z) , (((0 <= j_4) /\ (j_4 < best_idx_2)) -> ((Zlength ((Znth (j_4) (rows) ((@nil Z))))) < (best + 1 )))) ,
  (store_string cur str )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
|--
  (EX (best_idx: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ (0 < (i + 1 )) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < (i + 1 )) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < (i + 1 ))) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= strings_size_pre) ” 
  &&  “ (rows_well_formed_12 rows strings_size_pre ) ” 
  &&  “ ((i + 1 ) = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (row_ptr = 0) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
.

Definition p012_longest_return_wit_1 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (best: Z) (best_idx_2: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (0 < i)) (PreH6 : (0 <= best_idx_2)) (PreH7 : (best_idx_2 < i)) (PreH8 : ((best + 1 ) = (Zlength ((Znth (best_idx_2) (rows) ((@nil Z))))))) (PreH9 : forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH10 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx_2)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 )))) ,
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

Definition p012_longest_return_wit_2 := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (out: Z) (best: Z) (i: Z) (PreH1 : (i >= strings_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= strings_size_pre)) (PreH4 : (rows_well_formed_12 rows strings_size_pre )) (PreH5 : (i = 0)) (PreH6 : (best = (-1))) (PreH7 : (out = 0)) ,
  (CharPtrArray2.full strings_pre strings_size_pre rows )
|--
  (“ (strings_size_pre = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (problem_12_spec_none_z rows ) ”
  &&  (CharPtrArray2.full strings_pre strings_size_pre rows ))
  ||
  (EX (row_ptr: Z)  (best_idx: Z) ,
  “ (0 < strings_size_pre) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < strings_size_pre) ” 
  &&  “ (out = row_ptr) ” 
  &&  “ (problem_12_spec_some_z rows best_idx ) ”
  &&  (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx row_ptr rows )
  **  (((strings_pre + (best_idx * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth (best_idx) (rows) ((@nil Z))))) (Znth (best_idx) (rows) ((@nil Z))) ))
.

Definition p012_longest_partial_solve_wit_1_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (i: Z) (cur: Z) (best: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (cur <> 0)) (PreH4 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (i = 0)) (PreH8 : (best = (-1))) (PreH9 : (out = 0)) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ”
.

Definition p012_longest_partial_solve_wit_1_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (i: Z) (cur: Z) (best: Z) (out: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (cur <> 0)) (PreH4 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (i = 0)) (PreH8 : (best = (-1))) (PreH9 : (out = 0)) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (str))) ” 
  &&  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (i = 0) ” 
  &&  “ (best = (-1)) ” 
  &&  “ (out = 0) ”
  &&  (store_string cur str )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition p012_longest_partial_solve_wit_1 := p012_longest_partial_solve_wit_1_pure -> p012_longest_partial_solve_wit_1_aux.

Definition p012_longest_partial_solve_wit_2_pure := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (best_idx: Z) (row_ptr: Z) (i: Z) (cur: Z) (best: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (cur <> 0)) (PreH4 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 < i)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < i)) (PreH10 : ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH12 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 )))) ,
  ((( &( "len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "strings" ) )) # Ptr  |-> strings_pre)
  **  ((( &( "strings_size" ) )) # Int  |-> strings_size_pre)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out" ) )) # Ptr  |-> row_ptr)
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ”
.

Definition p012_longest_partial_solve_wit_2_aux := 
forall (strings_size_pre: Z) (strings_pre: Z) (rows: (@list (@list Z))) (str: (@list Z)) (best_idx: Z) (i: Z) (cur: Z) (best: Z) (PreH1 : (0 <= i)) (PreH2 : (i < strings_size_pre)) (PreH3 : (cur <> 0)) (PreH4 : ((Znth (i) (rows) ((@nil Z))) = (c_string (str)))) (PreH5 : (valid_string str )) (PreH6 : ((string_length (str)) < INT_MAX)) (PreH7 : (0 < i)) (PreH8 : (0 <= best_idx)) (PreH9 : (best_idx < i)) (PreH10 : ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z))))))) (PreH11 : forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 )))) (PreH12 : forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 )))) ,
  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur str )
|--
  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < strings_size_pre) ” 
  &&  “ (cur <> 0) ” 
  &&  “ ((Znth (i) (rows) ((@nil Z))) = (c_string (str))) ” 
  &&  “ (valid_string str ) ” 
  &&  “ ((string_length (str)) < INT_MAX) ” 
  &&  “ (0 < i) ” 
  &&  “ (0 <= best_idx) ” 
  &&  “ (best_idx < i) ” 
  &&  “ ((best + 1 ) = (Zlength ((Znth (best_idx) (rows) ((@nil Z)))))) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < i)) -> ((Zlength ((Znth (j) (rows) ((@nil Z))))) <= (best + 1 ))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < best_idx)) -> ((Zlength ((Znth (j_2) (rows) ((@nil Z))))) < (best + 1 ))) ”
  &&  (store_string cur str )
  **  (CharPtrArray2.missing_i strings_pre strings_size_pre i cur rows )
  **  (((strings_pre + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
.

Definition p012_longest_partial_solve_wit_2 := p012_longest_partial_solve_wit_2_pure -> p012_longest_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
Include char_array_Strategy_Correct.

Axiom proof_of_p012_longest_safety_wit_1 : p012_longest_safety_wit_1.
Axiom proof_of_p012_longest_safety_wit_2 : p012_longest_safety_wit_2.
Axiom proof_of_p012_longest_safety_wit_3 : p012_longest_safety_wit_3.
Axiom proof_of_p012_longest_safety_wit_4 : p012_longest_safety_wit_4.
Axiom proof_of_p012_longest_safety_wit_5 : p012_longest_safety_wit_5.
Axiom proof_of_p012_longest_safety_wit_6 : p012_longest_safety_wit_6.
Axiom proof_of_p012_longest_safety_wit_7 : p012_longest_safety_wit_7.
Axiom proof_of_p012_longest_safety_wit_8 : p012_longest_safety_wit_8.
Axiom proof_of_p012_longest_entail_wit_1 : p012_longest_entail_wit_1.
Axiom proof_of_p012_longest_entail_wit_2_1 : p012_longest_entail_wit_2_1.
Axiom proof_of_p012_longest_entail_wit_2_2 : p012_longest_entail_wit_2_2.
Axiom proof_of_p012_longest_entail_wit_3_1 : p012_longest_entail_wit_3_1.
Axiom proof_of_p012_longest_entail_wit_3_2 : p012_longest_entail_wit_3_2.
Axiom proof_of_p012_longest_entail_wit_4_1 : p012_longest_entail_wit_4_1.
Axiom proof_of_p012_longest_entail_wit_4_2 : p012_longest_entail_wit_4_2.
Axiom proof_of_p012_longest_entail_wit_5_1 : p012_longest_entail_wit_5_1.
Axiom proof_of_p012_longest_entail_wit_5_2 : p012_longest_entail_wit_5_2.
Axiom proof_of_p012_longest_entail_wit_5_3 : p012_longest_entail_wit_5_3.
Axiom proof_of_p012_longest_entail_wit_5_4 : p012_longest_entail_wit_5_4.
Axiom proof_of_p012_longest_return_wit_1 : p012_longest_return_wit_1.
Axiom proof_of_p012_longest_return_wit_2 : p012_longest_return_wit_2.
Axiom proof_of_p012_longest_partial_solve_wit_1_pure : p012_longest_partial_solve_wit_1_pure.
Axiom proof_of_p012_longest_partial_solve_wit_1 : p012_longest_partial_solve_wit_1.
Axiom proof_of_p012_longest_partial_solve_wit_2_pure : p012_longest_partial_solve_wit_2_pure.
Axiom proof_of_p012_longest_partial_solve_wit_2 : p012_longest_partial_solve_wit_2.

End VC_Correct.
